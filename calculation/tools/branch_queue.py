"""Local FEFF branch queue. The queue only sees public requests and trusted solver paths."""
from copy import deepcopy
from datetime import datetime
from pathlib import Path
from threading import Event
import io
import json
import re
import secrets
import shutil
import zipfile

import branches
from branch_runner import check, write


def now():
    return datetime.now().astimezone().isoformat(timespec='microseconds')


def snapshot(folder, info):
    """Atomic progress file. The full report lives exclusively in the immutable evidence tree."""
    temp = folder/('info-'+secrets.token_hex(6)+'.part')
    write(temp,info)
    temp.replace(folder/'info.json')


def result_path(folder):
    return folder/'evidence'/'report.json'


def error_text(exc):
    if isinstance(exc,OSError) and not isinstance(exc,InterruptedError):
        return '无法读取本机计算文件，请检查运行目录和程序。'
    return re.sub(r'(?:/Users/|/home/|file://)\S+', '本机文件', str(exc)[:300])


class BranchQueue:
    def __init__(self, jobs):
        self.jobs = jobs
        self.root = Path(jobs.home)/'.local'/'branches'
        self.outbox = self.root.parent/'outbox'
        self.futures = {}

    def folder(self, key):
        check(type(key) is str and re.fullmatch('[0-9a-f]{20}',key),'无效的分支作业编号。')
        folder = self.root/key
        check((folder/'info.json').is_file() and not folder.is_symlink(), '没有找到分支作业。')
        return folder

    def read(self, key, include_report=True):
        folder = self.folder(key)
        info = branches.read(folder/'info.json')
        check(info['id']==key,'分支作业索引不一致。')
        if info['state'] in ('queued','running'):
            flag = self.jobs.events.get(key)
            if flag is None:
                info.update(state='interrupted',error='服务已重启。可保留历史并从相同条件新建作业。')
            elif flag.is_set():
                info['cancelling']=True
        if include_report:
            info['report'] = None
            if info['state']=='done':
                report = branches.read(result_path(folder))
                check(report['id']==info['result'] and report['request']==info['request'],
                      '计算结果与作业不匹配。')
                info['report'] = report
        return info

    @staticmethod
    def new_job(key, request, frozen):
        return dict(id=key,created=now(),title=request['title'],request=request,state='queued',error='',
                    planHash=frozen['hash'],progress=dict(completed=0,total=frozen['total'],
                    stage='',role='',system='',repeat=0,state='queued'))

    def start(self, request):
        request = deepcopy(request)
        frozen = branches.plan(request)
        with self.jobs.lock:
            check(len(self.jobs.events)<4,'队列已满，请先等待现有任务完成。')
            key=secrets.token_hex(10)
            folder=self.root/key
            folder.mkdir(parents=True)
            info=self.new_job(key,request,frozen)
            self.jobs.events[key]=Event()
            try:
                snapshot(folder,info)
                self.futures[key] = self.jobs.executor.submit(self.worker,folder,info)
            except Exception:
                self.jobs.events.pop(key,None)
                raise
        return self.read(key)

    def cancel(self,key):
        folder=self.folder(key)
        with self.jobs.lock:
            event=self.jobs.events.get(key)
            if event is not None:
                event.set()
                future=self.futures.get(key)
                if future is not None and future.cancel():
                    info=branches.read(folder/'info.json')
                    info.update(state='cancelled',error='研究者在等待时取消了作业。',finished=now())
                    info['progress']['state']='cancelled'
                    snapshot(folder,info)
                    self.jobs.events.pop(key,None)
                    self.futures.pop(key,None)
        return self.read(key)

    @staticmethod
    def finish(info,report):
        check(info['planHash']==report['plan']['hash'] and
              info['request']==report['request'], '结束时的计划与排队时不一致。')
        info.update(result=report['id'],state='done',error='',decision=report['decision']['status'])
        info['progress'].update(completed=report['plan']['total'],state='done',stage='sfconv')

    def worker(self,folder,info):
        key=info['id']
        event=self.jobs.events[key]
        archive=folder/'evidence'

        def progress(status):
            info['progress']=dict(status)
            snapshot(folder,info)

        try:
            info.update(state='running',started=now())
            info['progress']['state']='running'
            snapshot(folder,info)
            if event.is_set():
                raise InterruptedError('研究者取消了作业。')
            check(branches.plan(info['request'])['hash']==info['planHash'],'排队后计划发生变化。')
            report=branches.run(info['request'],archive,home=self.jobs.home,progress=progress,cancel=event)
            branches.verify(report,archive)
            self.finish(info,report)
        except InterruptedError as exc:
            info.update(state='cancelled',error=error_text(exc))
        except Exception as exc:
            info.update(state='failed',error=error_text(exc))
        finally:
            with self.jobs.lock:
                if event.is_set():
                    info.update(state='cancelled',error='研究者取消了作业。')
                info['progress']['state']=info['state']
                info['finished']=now()
                try:
                    snapshot(folder,info)
                finally:
                    self.jobs.events.pop(key,None)
                    self.futures.pop(key,None)

    def records(self):
        records=[]
        for path in self.root.glob('*/info.json'):
            if re.fullmatch('[0-9a-f]{20}',path.parent.name):
                records.append(self.read(path.parent.name,False))
        return sorted(records,key=lambda r:r['created'],reverse=True)

    def verified(self,key,author=None):
        info=self.read(key)
        check(info['state']=='done', '请选择已完成且未取消的分支作业。')
        if author is not None:
            check(author==info['request']['author'], '作者与原稿不符。')
        report=branches.verify(info['report'],self.folder(key)/'evidence')
        check(report['plan']['hash']==info['planHash'], '投稿计划与原计划不一致。')
        return info,report

    def submit(self,key,author):
        check(type(author) is str and author, '需要作者署名。')
        info,report=self.verified(key,author)
        folder=self.folder(key)
        # The outbox is private. Only an explicit, reviewed Git contribution can publish a report.
        with self.jobs.lock:
            self.outbox.mkdir(exist_ok=True,parents=True)
            file=self.outbox/(report['id']+'.json')
            if file.exists():
                check(not file.is_symlink() and branches.canonical(branches.read(file))==branches.canonical(report),
                      '同名出站报告已改变，拒绝覆盖。')
            else:
                write(file,report)
            info=branches.read(folder/'info.json')
            if not info.get('submission'):
                info['submission']=dict(id=report['id'],file=file.name,state='outbox',created=now(),public=False)
                snapshot(folder,info)
        return self.read(key)

    def download(self,key,kind):
        info,report=self.verified(key)
        if kind=='outbox':
            check(info.get('submission',{}).get('id')==report['id'],'尚未保存到本机待投稿目录。')
            file=self.outbox/(report['id']+'.json')
            check(file.is_file() and not file.is_symlink() and
                  branches.canonical(branches.read(file))==branches.canonical(report), '待投稿文件缺失或改变。')
            return file.name,'application/json',file.read_bytes()
        check(kind=='archive','无效的下载类型。')
        data=io.BytesIO()
        folder=self.folder(key)/'evidence'
        with zipfile.ZipFile(data,'w',zipfile.ZIP_DEFLATED) as archive:
            for path in evidence_files(report):
                file=folder/path
                check(file.is_file() and not file.is_symlink() and file.resolve().is_relative_to(folder.resolve()),
                      '本机归档文件缺失或越界。')
                archive.write(file,path)
        return report['id']+'-private.zip','application/zip',data.getvalue()

    def import_archive(self,source):
        """Operator-only archive import. No HTTP action accepts filesystem paths."""
        source=Path(source)
        report=branches.verify(branches.read(source/'report.json'),source)
        with self.jobs.lock:
            existing=next((row for row in self.records() if row.get('result')==report['id']),None)
            if existing:
                return self.read(existing['id'])
            key=secrets.token_hex(10)
            folder=self.root/key
            target=folder/'evidence'
            for path in evidence_files(report):
                file=source/path
                check(file.is_file() and not file.is_symlink() and file.resolve().is_relative_to(source.resolve()),
                      '归档文件缺失或越界。')
                (target/path).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(file,target/path)
            branches.verify(report,target)
            info=self.new_job(key,report['request'],report['plan'])
            info.update(imported=True,started=report['environment']['started'],finished=now())
            info['progress'].update(report['plan']['schedule'][-1])
            self.finish(info,report)
            snapshot(folder,info)
        return self.read(key)

    def request(self,action,value):
        if action=='branch-plan':
            return branches.plan(value)
        if action=='branch-start':
            return self.start(value)
        if action=='branch-list':
            branches.keys(value,'','列表')
            return self.records()
        if action=='branch-verify':
            branches.keys(value,'report','复核')
            return branches.verify(value['report'])
        if action=='branch-submit':
            branches.keys(value,'id author','本机投稿')
            return self.submit(value['id'],value['author'])
        branches.keys(value,'id','分支作业')
        if action=='branch-cancel':
            return self.cancel(value['id'])
        check(action=='branch-get','没有该分支操作。')
        return self.read(value['id'])


def evidence_files(report):
    for name in ('plan.json','request.json','environment.json','report.json'):
        yield Path(name)
    for job in report['plan']['schedule']:
        path=Path(str(job['repeat']))/job['role']/job['system']
        for file in ('feff.inp','xmu.dat','log.txt','trial.json'):
            yield path/file

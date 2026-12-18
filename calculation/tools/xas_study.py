"""Dispatch only known research operations. Output includes hashes, no raw files."""
import tempfile
from pathlib import Path
from ofp import ROOT,require
from atlas_data import filehash

def runner(root,work,plan):
    require(not work.is_relative_to(root/'xas_atlas') and work!=root,'use an isolated work directory')
    work.mkdir(exist_ok=True,parents=True)
    folder=Path(tempfile.mkdtemp(prefix=plan+'-',dir=work))
    files={k:filehash(ROOT/k) for k in ['tools/xas_study.py','tools/atlas_data.py']}
    def local(op,args,ctx):
        if op=='rebuild':
            import scf_branch
            for k in ['tools/scf_branch.py','tools/workbench.py','engine/mixing.cpp']:
                files[k]=filehash(ROOT/k)
            ctx['paths'],sig=scf_branch.rebuild(folder)
            files.update({'runtime/'+k:v for k,v in sig.items()})
            return sig
        if op=='scf':
            import scf_branch
            return scf_branch.compare(ctx['paths'],folder,args[1])
        if op in ('atlas','pairs','noise'):
            import atlas_pairs
            files['tools/atlas_pairs.py']=filehash(ROOT/'tools/atlas_pairs.py')
            if op=='atlas':
                ctx['inventory']=atlas_pairs.inventory(root,work,files)
                return ctx['inventory']
            if op=='pairs':return atlas_pairs.pairs(root,work,ctx,files)
            return atlas_pairs.report(work,ctx,args[0])
        if op in ('atoms','potential','krylov'):
            import real_space as rs
            if op=='atoms':
                for k in ['tools/real_space.py','engine/projected.cpp','engine/inputs/FeO/base.inp','engine/inputs/Pd/base.inp']:
                    files[k]=filehash(ROOT/k)
                files['index/physics']=filehash(root/'xas_atlas/.data/physics.sqlite')
                ctx['atoms'],ctx['fields']=rs.atoms(root)
                return {k:filehash_field(v) for k,v in ctx['fields'].items()}
            if op=='potential':
                grids={m:{n:rs.potentials(ctx['atoms'],ctx['fields'],m,n) for n in [32,40]} for m in ['FeO','Pd']}
                ctx['grids']=grids
                return {m:[filehash_field([*v.values(),b]) for h,v,b in g.values()] for m,g in grids.items()}
            return rs.solve(ctx,folder)
        raise ValueError('unknown branch')

    return local,files

def filehash_field(arrays):
    import hashlib
    m=hashlib.sha256()
    for arr in arrays:m.update(arr.astype('<f8').tobytes())
    return m.hexdigest()

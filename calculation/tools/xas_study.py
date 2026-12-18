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
        if op=='atlas-map':
            import material_map
            files['tools/material_map.py']=filehash(ROOT/'tools/material_map.py')
            return material_map.run(root)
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
        if op in ('atlas','pairs','noise','retrieval','facilities'):
            import atlas_pairs
            files['tools/atlas_pairs.py']=filehash(ROOT/'tools/atlas_pairs.py')
            if op=='atlas':
                ctx['inventory']=atlas_pairs.inventory(root,work,files)
                return ctx['inventory']
            if op=='pairs':return atlas_pairs.pairs(root,work,ctx,files)
            if op=='facilities':
                import facilities
                files['tools/facilities.py']=filehash(ROOT/'tools/facilities.py')
                return facilities.run(root,files)
            if op=='retrieval':
                import retrieval
                files['tools/retrieval.py']=filehash(ROOT/'tools/retrieval.py')
                return retrieval.run(root,files)
            return atlas_pairs.report(work,ctx,args[0])
        if op in ('atoms','potential','krylov','octant','pipeline'):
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
            if op=='pipeline':
                import runtime_trial
                for mod in ['tools/runtime_trial.py','tools/octant.py']:files[mod]=filehash(ROOT/mod)
                return runtime_trial.run(root,folder)
            if op=='octant':
                import octant
                files['tools/octant.py']=filehash(ROOT/'tools/octant.py')
                return octant.compare(ctx,folder)
            return rs.solve(ctx,folder)
        raise ValueError('unknown branch')

    return local,files

def filehash_field(arrays):
    import hashlib
    m=hashlib.sha256()
    for arr in arrays:m.update(arr.astype('<f8').tobytes())
    return m.hexdigest()

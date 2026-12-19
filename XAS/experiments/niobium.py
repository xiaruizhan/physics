"""K-only isolated Nb atom to Aichi reference ion chamber. Conditional development test."""
import argparse
import json
from pathlib import Path
import numpy as np
from . import foils_check as foil
from src.currents import vectors

DENSITY_G_CM3 = 8.570
THICKNESS_CM = 12.7e-4
MOLAR_MASS = 92.90637
AVOGADRO = 6.02214076e23


def nb_transmission(sigma_Mb):
    (sigma,) = vectors(sigma_Mb)
    if np.any(sigma<0):
        raise ValueError('negative absorption')
    column = AVOGADRO*DENSITY_G_CM3*THICKNESS_CM/MOLAR_MASS
    return np.exp(-sigma*1.e-18*column)


def predict(blank, energy, upstream, sigma_Mb):
    """The target I2 and its scale, peaks and derivatives never enter this function."""
    e, i1, sigma = vectors(energy,upstream,sigma_Mb)
    return foil.predict_ref(*vectors(*blank),e,i1,nb_transmission(sigma))


def select(x):
    return dict(near_edge=(x>=18935.6)&(x<19085.6),anchor_window=abs(x-20000)<=1)


def compute(atlas_root, points=None):
    from src import atom
    from src.atomic_photo import photoionization
    root = Path(atlas_root)/'源数据'/'日本'/'nims_mdr_xdi'
    a = atom.solve(41,model='x')
    foil.require(a.converged,'unconverged Nb atom')
    meta, (eb,_,b1,b2) = foil.read(root,3920)
    ref = foil.compute(atlas_root)
    results = {}
    packet = {}
    for key in foil.REFERENCE:
        h,(e,_,i1,i2)=foil.read(root,key)
        foil.transfer_guard(meta,h)
        record = results[str(key)] = dict(sample=h['sample'],doi=h['doi'],input_sha256=h['sha256_data'])
        packet[str(key)] = {}
        for group,mask in select(e).items():
            x = e[mask]
            s = photoionization(a.r,a.v,a.u1s,a.eps_1s,x)
            y = predict((eb,b1,b2),x,i1[mask],s.sigma_Mb)
            exp = i2[mask]
            control = ref['nb_reference'][str(key)][group]
            record[group]=dict(**foil.errors(y,exp),open_points=int(np.count_nonzero(s.open_channel)),
                mean_sigma_Mb=float(np.mean(s.sigma_Mb)),
                nist_mare=control['mean_absolute_relative_error'],
                no_foil_mare=control['no_foil_mean_absolute_relative_error'])
            if group=='near_edge':
                delta=y/exp-1
                record[group]['posthoc']=dict(
                    below_signed=float(delta[x<18975.6].mean()),
                    above_signed=float(delta[x>=18995.6].mean()),
                    summed_signed=float(y.sum()/exp.sum()-1))
            packet[str(key)][group]=dict(energy_eV=x.tolist(),observed=exp.tolist(),
                predicted=y.tolist(),incident=i1[mask].tolist(),sigma_Mb=s.sigma_Mb.tolist())
    if points:
        points.write_text(json.dumps(packet,allow_nan=False))
    return dict(version='xas-nb-foil/1',scope='Aichi BL5S1 reference foil development only',
                prediction='isolated-atom K shell only',model='x',Z=41,threshold_eV=float(s.threshold_eV),
                areal_mass_g_cm2=DENSITY_G_CM3*THICKNESS_CM,blank=meta['doi'],
                blank_sha256=meta['sha256_data'],verified_blank=False,raw_adc=False,fit_parameters=0,
                incoming='I1',target='I2',eligible_for_material_ranking=False,rows=results)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas-root',type=Path,required=True)
    p.add_argument('--local-points',type=Path)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    out=compute(args.atlas_root,args.local_points)
    text=json.dumps(out,indent=2,allow_nan=False)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text,end='')

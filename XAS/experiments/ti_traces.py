"""Produce a local-only plot companion for fixed Ti controls. No raw publication."""
import argparse
import json
from pathlib import Path
import numpy as np

from . import aichi_ti, transfer
from .candidates_check import load_mp
from src.candidates import direction, signal, WINDOW


def export(root,index,screen):
    targets=transfer.experimental_bank(root,index,screen)
    bmm=targets['NSLS-II']
    samples=bmm|targets['scan1']|targets['scan2']
    for p in aichi_ti.PHASES:
        s=aichi_ti.load_scan(root,p)
        samples[s.product]=(p,s.energy_eV,signal('transmission',s.i0,s.it))
    data=load_mp(root,{(k[3:],'Ti','K') for k in screen['candidates']})[0]
    bank={k:v[1:] for k,v in bmm.items()}
    for (mid,_,_),d in data.items():
        bank['mp-'+mid]=(d['x'],d['y'])
    out={}
    for key,(_,e,y) in samples.items():
        sel=(e>=WINDOW[0])&(e<=WINDOW[1])
        x=e[sel]
        values=direction(x,y[sel])
        ref={}
        for k,(a,b) in bank.items():
            if k in bmm and key in bmm:
                continue
            if a[0]>x[0] or a[-1]<x[-1]:
                raise ValueError('energy extrapolation')
            ref[k]=direction(x,np.interp(x,a,b)).tolist()
        out[key]=dict(x=x.tolist(),signal=values.tolist(),references=ref)
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--atlas-root',type=Path,required=True)
    p.add_argument('--index',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args()
    screen=json.loads((Path(__file__).parents[1]/'results/candidates.json').read_text())
    a.output.write_text(json.dumps(export(a.atlas_root,a.index,screen),allow_nan=False)+'\n')

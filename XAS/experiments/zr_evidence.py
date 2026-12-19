"""Portable checks and optional replay of a prediction committed before reveal."""
import json
import math
from hashlib import sha256
from pathlib import Path
import numpy as np

from . import zirconium as zr

# Public commitment bb6464d19c9af72448ddd4b3f04bd0eecac84145
DIGEST='93d482790039fd3356f5b2b268a43c794706468449209680d995e2068380f033'


def verify(prior,result):
    if (prior['packet_sha256']!=DIGEST or prior['stage']!='prediction'
            or result['stage']!='reveal' or prior['fit_to_experiment'] or prior['verified_blank']
            or prior['eligible_for_material_ranking'] or prior['known_illumination']
            or prior['rows']!={'near_edge':474,'far_edge':286}
            or result['windows'].keys()!=zr.WINDOWS.keys()
            or prior['windows_eV_left_closed']!={k:list(v) for k,v in zr.WINDOWS.items()}
            or {k:v for k,v in prior.items() if k not in ('rows','stage')}!=
               {k:v for k,v in result.items() if k not in ('windows','stage')}):
        raise ValueError('changed Zr archive or stage')
    for k,count in prior['rows'].items():
        row=result['windows'][k]
        mae,mean=row['mean_absolute_relative_error'],row['signed_mean_relative_error']
        if (row['rows']!=count or not math.isfinite(mae) or not math.isfinite(mean)
                or mean<=-1 or not abs(mean)<=mae+1e-14):
            raise ValueError('invalid Zr score')
    d=prior['physics']
    delta=d['delta_scf_grid_eV']
    if (not math.isclose(d['delta_scf_eV'],(4*delta['4800']-delta['2400'])/3,rel_tol=1e-12)
            or len(d['occupied_subshells'])!=15
            or not all(0<=v<1.e-4 for v in d['non_K_interpolation_max_relative_error'].values())):
        raise ValueError('Zr numerical guards failed')


def replay(root, packet_path):
    raw=Path(packet_path).read_bytes()
    if sha256(raw).hexdigest()!=DIGEST:
        raise ValueError('wrong prediction file')
    packet=json.loads(raw)
    if raw!=zr.canonical(packet):
        raise ValueError('noncanonical packet')
    # Score the committed predictions only. Separately test numerical reproducibility.
    actual=zr.reveal(root,packet,expected_sha256=DIGEST)
    rebuilt,_=zr.predict(root)
    for name in zr.WINDOWS:
        a,b=[p['predictions'][name] for p in (packet,rebuilt)]
        if (a['row_index']!=b['row_index'] or a['energy_eV']!=b['energy_eV']
                or not np.allclose(a['predicted_I2'],b['predicted_I2'],rtol=1.e-7,atol=0)):
            raise ValueError('recomputed predictions changed')
    return actual

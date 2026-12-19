"""Construct a known transmission ambiguity, then test it at another thickness."""
import json
import argparse
from pathlib import Path
import numpy as np
from src.continuum import continuum, cross_section, stobbe
from src.hydrogen import HARTREE_TO_EV
from src.measurement import optical_depth


def run():
    # Synthetic hydrogen continuum above threshold only. The cross section has
    # units of Mb. Column densities are in units of 1e22 atoms/m².
    energies = np.linspace(14.,40.,521)
    k = np.sqrt(2*energies/HARTREE_TO_EV-1)
    mu = cross_section(continuum(k))
    settings = np.arange(16.,38.01,.25)
    sigma = .45
    passband = np.exp(-.5*((settings[:,None]-energies)/sigma)**2)
    passband[:,[0,-1]] *= .5
    phi = 1+(energies-27)/100
    density = np.array([.1,.9])
    fractions = np.array([.5,.5])
    mean = float(density@fractions)
    def observe(scale):
        return optical_depth(mu,passband,phi,scale*density,fractions)

    # The other hypothetical sample is spatially homogeneous. Construct its
    # effective spectrum algebraically from the first column only.
    equiv = -np.log(fractions@np.exp(-np.outer(density,mu)))/mean
    def alt(scale):
        return optical_depth(equiv,passband,phi,[scale*mean],[1.])

    first = observe(1.)
    second = observe(2.)
    test_alt = alt(2.)
    line = passband*phi
    linear = (line@(mu*mean))/line.sum(axis=1)
    uniform = optical_depth(mu,passband,phi,[mean],[1.])
    # Independent ordinary intensity-domain calculation with exact cross section.
    oracle = -np.log((line@(fractions@np.exp(-np.outer(2*density,cross_section(stobbe(k))))))/line.sum(axis=1))
    agreement = float(np.max(abs(first-alt(1.))))
    rejection = float(np.mean(abs(second-test_alt)))
    cross = float(np.max(abs(oracle-second)))
    return dict(schema='xas-transmission/1',kind='synthetic', eligible_for_material_ranking=False,
                spectrum='H 1s continuum', density_1e22_m2=density.tolist(),
                fractions=fractions.tolist(), sigma_eV=sigma, second_scale=2.,
                energy_eV=settings.tolist(), optical_depth=first.tolist(), doubled=second.tolist(),
                homogeneous_alt=test_alt.tolist(), single_alt=alt(1.).tolist(), single_max_abs=agreement,
                doubled_mae=rejection, analytical_doubled_max_abs=cross,
                ignoring_path_distribution_mae=float(np.mean(uniform-first)),
                averaging_after_log_bias=float(np.mean(linear-uniform)),
                passed=bool(agreement<1e-12 and rejection>.05 and cross<1e-7
                            and np.all(second<test_alt) and np.all(first<=uniform)
                            and np.all(uniform<=linear)))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    result=run()
    s=json.dumps(result,allow_nan=False,indent=2)+'\n'
    if args.output:
        args.output.write_text(s)
    else:
        print(s,end='')
    raise SystemExit(0 if result['passed'] else 1)

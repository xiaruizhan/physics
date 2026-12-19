"""Electrical-current predictions. None of the functions accepts target-dependent shifts."""
from dataclasses import dataclass
import numpy as np


def vectors(*columns):
    data = [np.asarray(x,dtype=float) for x in columns]
    if any(not x.size or x.ndim!=1 or x.shape!=data[0].shape or not np.isfinite(x).all()
           for x in data):
        raise ValueError('expected matching finite vectors')
    return data


def predict_it(i0, depth, *, gain, incident_dark, transmitted_dark):
    """Sample arm with externally specified detector gains and dark currents."""
    i0, depth = vectors(i0,depth)
    if (not np.isfinite([incident_dark,transmitted_dark,gain]).all() or gain<=0 or
            np.any(depth<0) or np.any(i0<=incident_dark)):
        raise ValueError('invalid attenuation, gain, dark current or incident current')
    return transmitted_dark + gain*(i0-incident_dark)*np.exp(-depth)


def require_order(x, *currents):
    if np.any(np.diff(x)<=0) or any(np.any(y<=0) for y in currents):
        raise ValueError('strictly ordered energy and positive currents required')


@dataclass(frozen=True)
class Calibration:
    uid: str
    energy: np.ndarray
    ratio: np.ndarray

    @classmethod
    def fit(cls, uid, energy, it, ir):
        x, it, ir = vectors(energy,it,ir)
        require_order(x,it,ir)
        if len(x)<2 or not uid:
            raise ValueError('missing calibration or identity')
        return cls(uid,x.copy(),ir/it)

    def predict(self, uid, energy, it):
        """Only the reference arm. It is an input here and cannot be a prediction."""
        x, it = vectors(energy,it)
        require_order(x,it)
        if not uid or uid == self.uid:
            raise ValueError('calibration leakage')
        if x[0]<self.energy[0] or x[-1]>self.energy[-1]:
            raise ValueError('no extrapolation')
        return it*np.interp(x,self.energy,self.ratio)


def evaluate(prediction, target):
    pred, y = vectors(prediction,target)
    if np.any(pred<=0) or np.any(y<=0):
        raise ValueError('log metrics require positive currents')
    absolute = abs(pred-y)
    return dict(mae_nA=float(absolute.mean()), relative_l1=float(absolute.sum()/y.sum()),
                log_mae=float(np.mean(abs(np.log(pred/y)))))

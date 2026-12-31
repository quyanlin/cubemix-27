"""Optional construction of the integer features used by refined.py.
Rounding and eigenvector basis choices are immaterial to validity.
Use the supplied frozen vectors for the actual tests."""
import sys
import numpy as np
from geom import mv
c,e=mv('c'),mv('e')
t=(c[:,:,None]*24+e[:,None,:]).reshape(18,-1)
z,u=np.linalg.eigh(np.eye(576)[t].mean(0))
with open(sys.argv[1],'x') as f:
    for label,(s,d,m) in enumerate([(.88888889,12,2),(.86672941,88,2),(.86036735,96,2),(.85398291,84,1)]):
        h=u[:,abs(z-s)<1.e-6]
        assert h.shape==(576,m)
        for v in h.T:print(label,d,*np.rint(v*2**20).astype(int),file=f)

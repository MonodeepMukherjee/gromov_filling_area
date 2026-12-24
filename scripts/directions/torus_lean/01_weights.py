"""Integer data for the n = 12, mesh 1 torus calibration."""
import json, os
REPO=os.path.abspath(os.path.join(os.path.dirname(__file__),'../../..'))
import numpy as np
n=12
d=json.load(open(os.path.join(REPO,'results/directions/torus_n12_m1.json')))
SC=2**20
W=np.zeros((n,12,12),dtype=np.int64)
for k,a,b,v in d['table']: W[k,a,b]=round(v*SC)
# symmetries (cells a <-> odd q = 2a-11)
bad=0
for k in range(1,n):
    for a in range(12):
        for b in range(12):
            assert W[k,a,b]==W[k,b,a]==W[n-k,b,11-a]==W[k,11-a,11-b]
print('symmetric ok; max', W.max(), W.min(), 'nonzero', (W!=0).sum())
sup=[(k,a,b) for k in range(1,n) for a in range(12) for b in range(12) if W[k,a,b]!=0]
# support vs admissible pairs |qa-qb|<=2k, |qa+qb|<=2(n-k)
adm=[(k,a,b) for k in range(1,n) for a in range(12) for b in range(12)
     if abs((2*a-11)-(2*b-11))<=2*k and abs((2*a-11)+(2*b-11))<=2*(n-k)]
print(len(sup),len(adm),set(sup)<=set(adm))
for k in range(1,7):
    print('k',k)
    print(W[k])
np.save('W.npy',W)

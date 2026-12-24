"""Integer diagonals for each canonical box: 2h = sum D_i|v_i|^2 - 2 sum w_ij det(v_i,v_j) >= 0."""
import numpy as np, os, pickle, sys, time
REPO=os.path.abspath(os.path.join(os.path.dirname(__file__),'../../..'))
sys.path.insert(0,os.path.join(REPO,'scripts/directions'))
import verify_torus as V
from concurrent.futures import ProcessPoolExecutor
n=12; SC=2**20
W=np.load('W.npy'); reps=np.array(pickle.load(open('reps.pkl','rb')))
cells=(reps+11)//2
WF=W/SC
def one(part):
    rng=np.random.default_rng(1)
    B=cells[part]
    H=V.hermitian(n,WF,B)
    v,Z=V.ascent(H,rng,4,400)
    D=np.einsum('bi,bij,bj->bi',Z.conj(),H,Z).real
    lam=np.linalg.eigvalsh(H-D[:,:,None]*np.eye(n))[:,-1]
    D=D+np.maximum(lam,0)[:,None]
    hard=np.flatnonzero(D.sum(1)>1-1e-4)
    if len(hard):
        v2,Z2=V.ascent(H[hard],rng,2*n,3000); v[hard]=np.maximum(v[hard],v2)
        E=np.einsum('bi,bij,bj->bi',Z2.conj(),H[hard],Z2).real
        E=E+np.maximum(np.linalg.eigvalsh(H[hard]-E[:,:,None]*np.eye(n))[:,-1],0)[:,None]
        bt=E.sum(1)<D[hard].sum(1); D[hard[bt]]=E[bt]
    return part,v,D
if __name__=='__main__':
    t=time.time(); m=len(reps); parts=np.array_split(np.arange(m),60)
    vv=np.zeros(m); DD=np.zeros((m,n))
    with ProcessPoolExecutor(2) as ex:
        for p,v,D in ex.map(one,parts): vv[p]=v; DD[p]=D
    s=DD.sum(1)
    print('time',time.time()-t,'max true',vv.max(),'max cert',s.max())
    for th in (1.0001,1.00005,1.0,0.9999,0.9998,0.9995,0.999,0.99,0.9,0.5): print(th,(s>th).sum())
    np.savez('diag0.npz',v=vv,D=DD)

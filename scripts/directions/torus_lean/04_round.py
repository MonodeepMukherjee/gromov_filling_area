"""Fix the hard box by SDP, round D to integers (scale 2^20, D = 2d), test with the exact integer elimination."""
import numpy as np, os, pickle, sys, time
REPO=os.path.abspath(os.path.join(os.path.dirname(__file__),'../../..'))
sys.path.insert(0,os.path.join(REPO,'scripts/directions'))
import verify_torus as V
n=12; SC=2**20; UP=2**10
W=np.load('W.npy'); reps=np.array(pickle.load(open('reps.pkl','rb'))); cells=(reps+11)//2
z=np.load('diag0.npz'); D=z['D'].copy()
H=lambda b: V.hermitian(n,W/SC,cells[b:b+1])[0]
bad=np.flatnonzero(D.sum(1)>1)
for b in bad:
    D[b]=V.sdp_diag(H(b),D[b]); print('box',b,reps[b],'true',z['v'][b],'sdp',D[b].sum())
def ldl(DI,WI):
    """sound rounded elimination on ints; returns min pivot or None"""
    # rows: delta_i, list of (a,b) for j>i ; form sum delta|z|^2 + 2 sum (a Re + b Im); b = -w
    m=len(DI)
    de=[int(x)*UP for x in DI]
    A=[[0]*(m-i-1) for i in range(m)]
    B=[[-int(WI[i][j])*UP for j in range(i+1,m)] for i in range(m)]
    mp=None
    while de:
        d0=de[0]
        if d0<=0: return None
        mp=d0 if mp is None else min(mp,d0)
        c=A[0]; s=B[0]; k=len(c)
        nd=[];nA=[];nB=[]
        for i in range(k):
            nd.append(de[i+1]-((c[i]*c[i]+s[i]*s[i])//d0+1)-2*(k-1))
            nA.append([A[i+1][j-i-1]-(c[i]*c[j]+s[i]*s[j])//d0 for j in range(i+1,k)])
            nB.append([B[i+1][j-i-1]-(c[i]*s[j]-s[i]*c[j])//d0 for j in range(i+1,k)])
        de,A,B=nd,nA,nB
    return mp
CAP=2*SC  # sum D_i <= 2 C * SC with C = 1 (+ slack)
res=np.zeros((len(reps),n),dtype=np.int64); worst=0; fails=0; mins=[]
t=time.time()
for b in range(len(reps)):
    WI=[[int(W[j-i,cells[b,i],cells[b,j]]) if j>i else 0 for j in range(n)] for i in range(n)]
    s=D[b].sum()
    # spread the slack: aim for total <= CAP - small; add eta to every diagonal
    eta=min(max((1-s)/n,0)*0.5,1e-3)
    DI=[int(np.floor(2*(D[b,i]+eta)*SC)) for i in range(n)]
    add=0
    while ldl(DI,WI) is None:
        add+=1; DI=[x+1 for x in DI]
        if add>40: break
    mp=ldl(DI,WI)
    if mp is None: fails+=1; print('fail',b,s); continue
    res[b]=DI; mins.append(mp); worst=max(worst,sum(DI))
print('fails',fails,'worst sum/2SC',worst/(2*SC),'min pivot',min(mins),'time',time.time()-t, 'max D',res.max(), 'min D', res.min())
np.save('DI.npy',res)

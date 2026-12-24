"""Generate certificate chunks in DFS order. Sequence l=(l_0..l_11), cells 0..11, built from l_11 = h (max) downwards."""
import numpy as np, pickle, sys, collections
n=12
W=np.load('W.npy'); reps=pickle.load(open('reps.pkl','rb')); DI=np.load('DI.npy')
OFF=32768; WB=19; DB=20
def code(l): return sum(x<<(4*i) for i,x in enumerate(l))
def rotc(y): return (y>>4)+((11-(y&15))<<44)
def images(l):
    out=[]
    for c in (code(l),code(l[::-1])):
        for _ in range(24): out.append(c); c=rotc(c)
    return out
def rot(l): return l[1:]+(11-l[0],)
def orbit_with_perm(l):
    """yield (image, perm) where image[i] corresponds to original index perm[i]"""
    for base,perm in ((tuple(l),tuple(range(n))),(tuple(l[::-1]),tuple(range(n-1,-1,-1)))):
        c,p=base,perm
        for _ in range(24):
            yield c,p
            c=c[1:]+(11-c[0],); p=p[1:]+(p[0],)
# D of the canonical representative (canonical = max code, little endian, l_11 most significant)
cert={}
for q,d in zip(reps,DI):
    l=tuple((x+11)//2 for x in q)
    best=max(orbit_with_perm(l),key=lambda t:code(t[0]))
    cert[best[0]]=tuple(int(d[i]) for i in best[1])
print(len(cert))
def canon(l):
    x=code(l); return max(images(l))<=x
def walk(h,m,l,out,stats):
    """l tuple, head = last added; m remaining"""
    stats['nodes']+=1
    x=l[0]
    if m==0:
        if 10<=x+h<=12:
            stats['leaves']+=1
            if canon(l): out.append(l)
        return
    m-=1
    if 12-h<=x: walk(h,m,(x-1,)+l,out,stats)
    if x+h<=12+m: walk(h,m,(x,)+l,out,stats)
    if x+1<=h and x+1+h<=12+m: walk(h,m,(x+1,)+l,out,stats)
def frontier(h,m,l,depth):
    if depth==0: yield l,m; return
    x=l[0]; m-=1
    if 12-h<=x: yield from frontier(h,m,(x-1,)+l,depth-1)
    if x+h<=12+m: yield from frontier(h,m,(x,)+l,depth-1)
    if x+1<=h and x+1+h<=12+m: yield from frontier(h,m,(x+1,)+l,depth-1)
if __name__=='__main__':
    P=int(sys.argv[1]) if len(sys.argv)>1 else 4
    st=collections.Counter(); chunks=[]
    for h in range(6,12):
        for l,m in frontier(h,11,(h,),P):
            out=[]; walk(h,m,l,out,st); chunks.append((l,m,out))
    tot=sum(len(c[2]) for c in chunks)
    print('chunks',len(chunks),'canon',tot,dict(st),'max chunk',max(len(c[2]) for c in chunks),'empty',sum(not c[2] for c in chunks))
    assert tot==5659 and all(l in cert for c in chunks for l in c[2])
    pickle.dump((chunks,cert),open('chunks.pkl','wb'))

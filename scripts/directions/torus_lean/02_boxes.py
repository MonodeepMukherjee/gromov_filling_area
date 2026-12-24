import numpy as np, time, sys
n=12
def rots(q):
    out=[]; c=list(q)
    for _ in range(24):
        out.append(tuple(c)); c=c[1:]+[-c[0]]
    return out
def images(q): return rots(q)+rots(q[::-1])
def canon(q): return max(images(tuple(q)))==tuple(q)
def quick(q):  # early exit version
    c=list(q); t=tuple(q)
    for _ in range(24):
        if tuple(c)>t: return False
        c=c[1:]+[-c[0]]
    c=list(q[::-1])
    for _ in range(24):
        if tuple(c)>t: return False
        c=c[1:]+[-c[0]]
    return True
leaves=0; nodes=0; reps=[]
def dfs(q):
    global leaves,nodes
    nodes+=1
    if len(q)==n:
        if abs(q[-1]+q[0])>2: return
        leaves+=1
        if quick(q): reps.append(tuple(q))
        return
    for s in (-2,0,2):
        x=q[-1]+s
        if abs(x)>q[0]: continue
        # admissibility: can we return to -q0 in the remaining steps
        rem=n-len(q)
        if abs(x+q[0])>2*rem: continue
        # prefix pruning: every start r with q_r==q_0 (or -q_0 -> negate) must not beat prefix
        dfs(q+[x])
t=time.time()
for q0 in range(1,13,2):
    a,b,c=leaves,nodes,len(reps)
    dfs([q0])
    print(q0, 'leaves',leaves-a,'nodes',nodes-b,'reps',len(reps)-c)
print(leaves,nodes,len(reps),time.time()-t)
import pickle; pickle.dump(reps,open('reps.pkl','wb'))
# orbit sizes
tot=sum(len(set(images(r))) for r in reps); print('sum orbit',tot)

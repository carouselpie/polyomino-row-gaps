# Exhaustive automaton check for k=3: every reachable state, no size cutoff.
# States that can no longer become connected are kept, so this covers a superset of what is needed.
import sys, itertools, time
from multiprocessing import Pool
from collections import Counter
def comps(k):
    if k==0: yield (); return
    for f in range(1,k+1):
        for r in comps(k-f): yield (f+1,)+r
def shapes(K):
    out=set()
    for c in comps(K):
        for seps in itertools.product((0,1,2),repeat=len(c)-1):
            segs=[[c[0]]]; inn=[[]]
            for i,s in enumerate(seps):
                if s==2: segs.append([c[i+1]]); inn.append([])
                else: segs[-1].append(c[i+1]); inn[-1].append(s)
            for up in (0,1):
                for dn in (0,1):
                    for i,(sg,se) in enumerate(zip(segs,inn)):
                        rows=[1] if (up if i==0 else 1) else []
                        for j,n in enumerate(sg):
                            rows.append(n)
                            if j<len(se) and se[j]==1: rows.append(1)
                        if (dn if i==len(segs)-1 else 1): rows.append(1)
                        out.add(tuple(rows))
    return sorted(out)
def step(nb,ph,lab,bits):
    k=len(nb); new=[]
    for r in range(k):
        p=ph[r]
        if p%2==0:
            if bits[r]:
                if p==2*nb[r]: return None
                new.append(p+1)
            else: new.append(p)
        else: new.append(p if bits[r] else p+1)
    L=list(lab)
    for r in range(k):
        if new[r]%2: 
            if ph[r]%2==0: L[r]=100+r
        else: L[r]=-1
    for r in range(k-1):
        if bits[r] and bits[r+1] and L[r]!=L[r+1]:
            a,b=L[r],L[r+1]; L=[a if v==b else v for v in L]
    m={}; return tuple(new),tuple(-1 if v==-1 else m.setdefault(v,len(m)) for v in L)
def run(nb):
    k=len(nb); bs=list(itertools.product((0,1),repeat=k))[1:]
    st=((0,)*k,(-1,)*k); seen={st}; q=[st]; e=bad=0; sl=Counter()
    pot=lambda s:(sum(s[0]),-len(set(s[1])-{-1}))
    while q:
        s=q.pop(); ps=pot(s)
        for b in bs:
            t=step(nb,*s,b)
            if t is None: continue
            e+=1
            if t==s: sl[sum(b)]+=1
            elif not pot(t)>ps: bad+=1
            if t not in seen: seen.add(t); q.append(t)
    return nb,len(seen),e,bad,sl
if __name__=="__main__":
    t=time.time(); sh=shapes(3)
    sh.sort(key=lambda n:-len(n))
    with Pool(8) as p: R=p.map(run,sh,chunksize=1)
    sl=sum((r[4] for r in R),Counter())
    print("segment shapes",len(R),"states",sum(r[1] for r in R),"transitions",sum(r[2] for r in R),"not moving forward",sum(r[3] for r in R))
    print("self-loop sizes",dict(sorted(sl.items())),f"{time.time()-t:.0f}s")

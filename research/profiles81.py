"""Order 81. Test the structural prediction without using Kemperman's theorem.

Inputs from powers.md only: after translating the missing target to zero,
the fibre modulo 9 at zero is exactly {9,18,36,45,63,72}.
The number of occupied lifts in all other fibres is left unrestricted.
"""
from itertools import product, combinations
from collections import Counter
from math import gcd
from critical_orbits import omitted, orbit

def need(t,why):
    if not t:raise ValueError(why)

def count():
    m=9
    core=tuple(range(9,81,9))
    core=tuple(x for x in core if x%27)
    # For i and -i both occupied, all cross sums must belong to {0,27,54}
    # or their negative can be supplied by the core. Each side then has size <=3.
    options=[(a,b) for a in range(10) for b in range(10) if not a*b or max(a,b)<=3]
    # Compute the best possible two-sum sizes by direct enumeration in Z/9.
    minpairs=[min(len({(a+b)%9 for a,b in combinations(s,2)}) for s in combinations(range(9),k))
              for k in range(10)]
    # A repeated residue i (mod 9) can sum to zero three times for i=3,6.
    def single_max(i):
        values=tuple(range(i,81,9))
        return max(k for k in range(10) if any(0 in omitted(81,s) for s in combinations(values,k)))
    max_three=single_max(3);max_six=single_max(6)
    print('min pair sums',minpairs,'single-fibre maxima',max_three,max_six)
    def feasible(v):
        for i in range(1,9):
            for j in range(1,9):
                k=(-i-j)%9
                if not k or not v[k] or not v[i] or not v[j]:continue
                # Distinct fibres. All pair sums cover the opposite fibre if their sizes add to >9.
                if len({i,j,k})==3 and v[i]+v[j]>9:return False
                # Two distinct elements from i, one from k.
                if i==j and i!=k and minpairs[v[i]]+v[k]>9:return False
        return True
    opts36=[(x,y) for x,y in options if x<=max_three and y<=max_six]
    tallies=Counter();last=[]
    for (a,b),(c,d),(e,f) in product(options,repeat=3):
        for x,y in opts36:
            if a+b+c+d+e+f+x+y!=24:continue
            profile=(6,a,c,x,e,f,y,d,b);tallies['counts']+=1
            if feasible(profile):last.append(profile)
    print('eligible before pair tests',tallies['counts'],'survivors',last)
    need(last==[(6,3,3,3,3,3,3,3,3)],'another size profile')
    # Thus each opposite pair consists of inverse complete fibres modulo 27.
    winners=set();candidates=0
    for offsets in product(range(3),repeat=4):
        residues={9,18}
        for i,j in enumerate(offsets,1):
            x=i+9*j;residues.update([x,(-x)%27])
        a=tuple(x for x in range(81) if x%27 in residues)
        need(len(a)==30,'set size')
        candidates+=1
        holes=omitted(81,a)
        if 0 in holes:
            need(holes==[0],'multiple omissions')
            winners.add(a)
    print('explicit candidates',candidates,'omitting 0',len(winners))
    reference=tuple(x for x in range(81) if x%27<=9)
    aff=orbit(81,reference)
    all_failures={tuple(sorted((x+b)%81 for x in a)) for b in range(81) for a in winners}
    need(all_failures==aff and len(aff)==243,'classification prediction')
    print('PASS. Conditional on the core lemma only: 243 critical sets, one affine orbit.')
if __name__=='__main__': count()

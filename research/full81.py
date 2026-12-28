"""Independent n=81 inverse check. Uses only finite arithmetic modulo 9, 27, and 81.

No input from the core lemma or from Kemperman's theorem. Run from a clean
checkout with Python 3.11+. A profile records nine counts modulo 9.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb

def require(value,why):
    if not value:raise ValueError(why)

def holes(a,n):
    return set(range(n))-{(x+y+z)%n for x,y,z in combinations(a,3)}

def minima9():
    """No structural formula for minimum sumsets is assumed."""
    sizes=[9]*10
    both=[[9]*10 for _ in range(10)]
    for a in range(512):
        aa=[j for j in range(9) if a & (1<<j)]
        sizes[len(aa)]=min(sizes[len(aa)],len({(x+y)%9 for x,y in combinations(aa,2)}))
        for b in range(512):
            sums=0
            for j in aa:sums|=(b<<j)|(b>>(9-j))
            n=(sums&511).bit_count()
            both[len(aa)][b.bit_count()]=min(both[len(aa)][b.bit_count()],n)
    return sizes,both

def enumerate_profiles(t,restricted,ordinary):
    bounds=[9]*9
    tests=[[] for _ in range(9)]
    for i,j,k in combinations_with_replacement(range(9),3):
        if (i+j+k-t)%9:continue
        if i==k:
            bounds[i]=max(l for l in range(10)
               if any(t in holes(a,81) for a in combinations(range(i,81,9),l)))
        else:tests[k].append((i,j,k))
    v=[0]*9
    def possible(i,j,k):
        a,b,c=v[i],v[j],v[k]
        if a*b*c==0:return True
        if i==j:return restricted[a]+c<=9
        if j==k:return restricted[b]+a<=9
        return ordinary[a][b]+c<=9 and ordinary[b][c]+a<=9 and ordinary[c][a]+b<=9
    def extend(i,left):
        if i==9:
            require(left==0,'sum')
            yield tuple(v)
            return
        for value in range(max(0,left-sum(bounds[i+1:])),1+min(left,bounds[i])):
            v[i]=value
            if all(possible(*indices) for indices in tests[i]):
                yield from extend(i+1,left-value)
    return list(extend(0,30))

def check():
    restricted,ordinary=minima9()
    results={t:enumerate_profiles(t,restricted,ordinary) for t in (0,1)}
    for t,v in results.items():print('target',t,'profiles',len(v),v)
    require(not results[1],'unresolved nonmultiple of three')
    # Only now use smaller, independently enumerated orders (no structural assumption).
    from direct_count import raw
    small9,c9=raw(9,6);small27,c27=raw(27,12)
    require(c9==comb(9,6) and c27==comb(27,12),'incomplete smaller search')
    require(not any(t%3 for h in small27.values() for t in h),'small obstruction')
    # In residue i mod 3, a triple i+3a, i+3b, i+3c sums to 0 iff a+b+c=-i mod 27.
    profiles=[v for v in results[0] if all(sum(v[i::3])<12 for i in (1,2))]
    require(profiles==[(6,3,3,3,3,3,3,3,3)],'remaining profiles')
    zero=[a for a,h in small9.items() if 0 in h]
    require(zero==[(1,2,4,5,7,8)],'unexpected core')
    core={9*x for x in zero[0]}
    require(core==set(range(0,81,9))-set(range(0,81,27)),'bad core')
    # Opposite nonzero fibres: if x+y is a multiple of 9 but not 27, then -(x+y)
    # belongs to the core. Thus x+y=0 mod 27 for every such pair. As both
    # fibres have size 3, each must be a full class mod 27, opposite to its partner.
    winners=set();examined=0
    for offsets in product(range(3),repeat=4):
        residues={9,18}
        for i,r in enumerate(offsets,1):
            residues.update(((i+9*r)%27,(-i-9*r)%27))
        a=tuple(x for x in range(81) if x%27 in residues)
        require(len(a)==30 and core<=set(a),'candidate structure')
        examined+=1
        miss=holes(a,81)
        if 0 in miss:
            require(miss=={0},'second missing element')
            winners.add(a)
    translated={tuple(sorted((x+b)%81 for x in a)) for a in winners for b in range(81)}
    print('remaining profiles',profiles)
    print('enumerated candidates',examined,'missing zero',len(winners),'all critical sets',len(translated))
    # Form the predicted orbit only after enumerating all actual exceptions.
    ref=tuple(x for x in range(81) if x%27<=9)
    orbit={tuple(sorted((u*x+b)%81 for x in ref)) for u in range(81) if u%3 for b in range(81)}
    require(orbit==translated and len(orbit)==243,'classification')
    require(len(winners)==9 and all(len(holes(a,81))==1 for a in translated),'unique omission')
    print('PASS order 81. One affine orbit, all 243 sets have a unique omitted value.')
if __name__=='__main__':check()

"""Exhaust critical subsets for Z/9 and Z/27. No use of the Lean proof.
Run with Python 3.11+. The target normalisation is specific to powers of three.
"""
from collections import Counter
from itertools import combinations
from math import gcd,comb

def require(t):
    if not t: raise ValueError("check failed")

def omitted(n, A):
    return sorted(set(range(n)) - {sum(v) % n for v in combinations(A, 3)})

def search(n, size, target):
    """Branch on the next least element. Chosen pairs block their unique third element."""
    def visit(prefix, possible, needed):
        if needed == 0:
            yield prefix
            return
        while possible.bit_count() >= needed:
            bit = possible & -possible
            x = bit.bit_length()-1
            possible ^= bit
            remaining = possible
            for y in prefix:
                remaining &= ~(1 << ((target-x-y) % n))
            yield from visit(prefix+(x,),remaining,needed-1)
    yield from visit((),(1<<n)-1,size)

def orbit(n,A):
    return {tuple(sorted((u*x+b)%n for x in A))
            for u in range(1,n) if gcd(u,n)==1 for b in range(n)}

def solve(n):
    k = n//3+3
    normalized={t:set(search(n,k,t)) for t in (0,1)}
    total=set();rows=[]
    for A in sorted(normalized[0] | normalized[1]):
        if A in total:continue
        O=orbit(n,A)
        require(not (O & total))
        total.update(O)
        B=min(O)
        holes=omitted(n,B)
        require(bool(holes))
        rows.append((B,len(O),holes))
    counts=Counter(t for a in total for t in omitted(n,a))
    for t in (0,1):
        require(normalized[t]=={a for a in total if t in omitted(n,a)})
        require(not next(search(n,k+1,t),None))
    require(all(counts[t]==len(normalized[int(t%3!=0)]) for t in range(n)))
    require(all(omitted(n,a) for a in total))
    if n==9:
        require(total=={a for a in combinations(range(n),k) if omitted(n,a)})
    print(f'n={n}, k={k}, subsets={comb(n,k)}, critical={len(total)}, affine orbits={len(rows)}')
    print(f'omitting 0: {len(normalized[0])}, omitting 1: {len(normalized[1])}. None at size {k+1}.')
    for a,o,h in sorted(rows):
        print(f'  size {o:4}, missing {h}, representative {a}')
    return total

if __name__=='__main__':
    for n in (9,27):solve(n)

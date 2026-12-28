"""Enumerate all labelled subsets using cyclic bit masks. No normalisation, no orbit pruning.
State records all one-, two- and three-element sums of the chosen prefix.
An extension of a prefix covering every residue can never fail.
"""
from itertools import combinations
from math import comb

def raw(n,k):
    allbits=(1<<n)-1
    def translate(a,x):
        return ((a<<x)&allbits)|(a>>(n-x))
    winners={}
    def visit(start,left,ones,pairs,triples):
        if not left:
            if triples!=allbits:
                winners[tuple(i for i in range(n) if ones>>i&1)]=tuple(i for i in range(n) if not triples>>i&1)
            return 1
        if triples==allbits:return comb(n-start,left)
        size=0
        for v in range(start,n-left+1):
            size+=visit(v+1,left-1,ones|(1<<v),pairs|translate(ones,v),triples|translate(pairs,v))
        return size
    count=visit(0,k,0,0,0)
    if count!=comb(n,k):raise ValueError('missing subsets')
    return winners,count

def verify(n):
    from critical_orbits import solve, omitted
    k=n//3+3
    winners,count=raw(n,k)
    # Only after the raw search do we consult the second implementation.
    if set(winners)!=solve(n):raise AssertionError(n)
    if not all(list(h)==omitted(n,a) for a,h in winners.items()):raise AssertionError('hole set mismatch')
    if max(len(h) for h in winners.values())!=1:raise AssertionError('more than one hole')
    for a,holes in winners.items():
        for v in set(range(n))-set(a):
            if omitted(n,a+(v,)):raise AssertionError('extension not covering')
    print('Direct labelled check:',count,'subsets accounted for,',len(winners),'exceptions, each omits a single residue.')
if __name__=='__main__':
    for n in (9,27):verify(n)
    print('PASS two independent counts; all one-element extensions cover.')

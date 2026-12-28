"""Independent checks of the restricted three-sum thresholds and witnesses."""
from __future__ import annotations
import argparse
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
from check import missing_example


def ensure(ok,detail):
    if not ok:
        raise ValueError(detail)


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def bonus(q):
    return max([2,3 if q%3==0 or q==5 else 2]+[q//d for d in range(2,q+1,3) if q%d==0])


def value(n):
    if n%3==0:
        return n//3+bonus(n//3)+1
    if n%2==0 and n>=12:
        return n//2+1
    raise ValueError("Use one of the proved branches.")


def statement(n):
    p=next((d for d in range(2,n+1,3) if n%d==0 and prime(d)),None)
    if p is None:
        return n//3+(4 if n%9==0 else 3)
    base=n//p*(p+1)//3
    return base+(3 if n==p or n==15 else 2 if n==3*p else 1)


def witness(n):
    if n%2==0:
        return list(range(0,n,2)),1
    q=n//3
    b=bonus(q)
    if b==2:
        return list(range(q+2)),1
    if q==5:
        return [1,2,4,7,8,11,13,14],0
    if b==3 and q%3==0:
        return [a for a in range(n) if a%q<=q//3],2*q
    d=q//b
    return [a for a in range(n) if a%d<=d//3],d-1


def verify(n):
    A,t=witness(n)
    S=set(A)
    ensure(len(S)==len(A)==value(n)-1 and S<=set(range(n)),("wrong size",n))
    for a,b in combinations(A,2):
        c=(t-a-b)%n
        ensure(c==a or c==b or c not in S,("represented",n,t,a,b,c))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--record",action="store_true")
    args=ap.parse_args()
    lines=[]
    def say(s):
        lines.append(s)
        print(s,flush=True)
    tests=0
    for n in range(11,3001):
        if gcd(n,6)>1:
            ensure(value(n)==statement(n),("statement",n,value(n),statement(n)))
            if n%6==0:
                ensure(value(n)==n//2+1,("overlap",n))
            tests+=1
    say(f"PASS. {tests} moduli from 11 to 3000 compared with the prime-divisor form of Proposition 15.")
    examples=[n for n in range(11,751) if gcd(n,6)>1]+[3,9]
    for n in examples:
        verify(n)
    say(f"PASS. {len(examples)} lower witnesses. Tested every pair and its only possible complement.")
    cases=0
    for n in [3,9]+[n for n in range(11,31) if gcd(n,6)>1]:
        size=value(n)
        calls=0
        for t in range(n):
            # All targets are tested, even where translation makes them equivalent.
            miss,count=missing_example(n,size,t)
            ensure(miss is None,("counterexample",n,size,t,miss))
            calls+=count
            cases+=1
        say(f"Z/{n}: threshold {size}, all {n} targets, {calls} search nodes.")
    say(f"PASS. {cases} direct target checks, without a quotient or a sumset theorem.")
    say("These are finite cross-checks. The universal statements are proved separately in Lean.")
    path=Path(__file__).resolve().parents[1]/"verification/finite.txt"
    data="\n".join(lines)+"\n"
    if args.record:
        path.write_text(data,encoding="utf-8")
    elif path.is_file():
        ensure(path.read_text(encoding="utf-8")==data,"Recorded output differs")
if __name__=="__main__":
    main()

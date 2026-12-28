"""Check the compact formula and all its elementary witnesses, then search small orders."""
from ctypes import CDLL,c_int,c_uint,c_uint64,POINTER,byref
from itertools import combinations
from pathlib import Path
from math import gcd,isqrt
import os,sys,subprocess,shutil,argparse
from check import missing_example
from finite import statement,ensure

ROOT=Path(__file__).resolve().parents[1]
def predicted(n):
    extra=max([9 if n%9==0 or n in (10,15) else 7]+[n//d for d in range(2,n+1,3) if n%d==0])
    return min(n,(n+extra)//3)+1

def lower(n):
    if n<=3:
        return list(range(n)),1%n
    if n==10:
        return [1,2,4,6,8,9],0
    if n==15:
        return [1,2,4,7,8,11,13,14],0
    if n%9==0 and n//3+4==predicted(n):
        q=n//3
        return [i for i in range(n) if i%q<=q//3],2*q
    size=predicted(n)-1
    if size==(n+7)//3:
        return list(range(size)),2
    d=next(d for d in range(2,n+1,3) if n%d==0 and (d+1)//3*(n//d)==size)
    return [i for i in range(n) if i%d<=d//3],d-1

def build():
    target=ROOT/".build"/"enumeration"
    target.mkdir(exist_ok=True,parents=True)
    win=os.name=="nt"
    exe=target/("exact.dll" if win else "exact.so")
    home=Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0"
    local=home/"bin/clang.exe"
    if win and local.is_file() and not os.getenv("CC"):
        cc,extra=str(local),["-L"+str(home/"lib")]
    else:
        cc=os.getenv("CC") or shutil.which("clang") or shutil.which("gcc")
        extra=[] if win else ["-fPIC"]
    ensure(cc,"Set CC to a clang or gcc executable.")
    cmd=[cc,"-O3","-Wall","-Wextra","-Werror","-shared",str(ROOT/"tools/exact.c"),"-o",str(exe),*extra]
    subprocess.run(cmd,check=True)
    f=CDLL(str(exe)).misses
    f.restype=c_int
    f.argtypes=[c_uint,c_uint,c_uint,POINTER(c_uint64),POINTER(c_uint64)]
    def test(n,m,t):
        bits,calls=c_uint64(),c_uint64()
        status=f(n,m,t,byref(bits),byref(calls))
        ensure(status in (0,1),("input",n,m,t))
        ex=tuple(i for i in range(n) if bits.value>>i&1) if status else None
        if status:
            ensure(len(ex)==m and all(sum(row)%n!=t for row in combinations(ex,3)),("wrong witness",ex))
        return ex,calls.value
    return test

def run(end):
    out=[]
    def say(s):
        out.append(s)
        print(s,flush=True)
    for n in range(11,10001):
        ensure(predicted(n)==statement(n),("formula",n))
    say("PASS. The compact divisor maximum matches Proposition 15 on all 9990 orders from 11 to 10000.")
    for n in range(1,801):
        A,t=lower(n)
        S=set(A)
        ensure(len(A)==len(S)==predicted(n)-1 and S<=set(range(n)),("size",n))
        for a,b in combinations(A,2):
            c=(t-a-b)%n
            ensure(c in (a,b) or c not in S,("sum",n,a,b,c,t))
    say("PASS. Checked a lower witness at each order from 1 to 800, including 10 and 15.")
    test=build()
    small=0
    for n in range(1,20):
        for t in range(n):
            for m in range(n+2):
                ensure(test(n,m,t)==missing_example(n,m,t),("search",n,m,t))
                small+=1
    say(f"PASS. Matching witnesses and node counts from C and Python on {small} small inputs.")
    say("Direct search for any set of the proposed threshold size that misses a target.")
    say("Up to order 30 every target is checked. Above 30, representatives are 0 and, if 3 divides n, 1.")
    visits=cases=0
    for n in range(1,end+1):
        th=predicted(n)
        targets=range(n) if n<=30 else ((0,1) if n%3==0 else (0,))
        calls=0
        for t in targets:
            ex,nodes=test(n,th,t)
            ensure(ex is None,("counterexample",n,t,ex))
            calls+=nodes
            cases+=1
        visits+=calls
        say(f"n={n:2d}   threshold={th:2d}   targets={len(targets):2d}   nodes={calls}")
    say(f"PASS. {cases} target checks. {visits} nodes. All positive orders through {end} agree.")
    say("This finite calculation is supplementary. The Lean proof does not call this search.")
    return "\n".join(out)+"\n"

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--end",type=int,default=60)
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    ensure(1<=args.end<=63 and (not args.record or args.end==60),"Use 1..63, and the default for the permanent log.")
    data=run(args.end)
    log=ROOT/"verification/all-finite.txt"
    if args.record: log.write_text(data,encoding="utf-8")
    elif args.end==60 and log.is_file():
        ensure(log.read_text(encoding="utf-8")==data,"Finite log differs")

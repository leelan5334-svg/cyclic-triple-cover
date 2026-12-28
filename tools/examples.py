"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

# 独立枚举小阶数的漏项集合，不调用项目中的搜索器。
def threshold(n):
    e=9 if n%9==0 or n in (10,15) else 7
    e=max([e]+[n//d for d in range(2,n+1,3) if n%d==0])
    return min(n,(n+e)//3)+1
for n in range(1,16):
    cand=threshold(n)
    def covers(a):return len({sum(t)%n for t in combinations(a,3)})==n
    assert any(not covers(a) for a in combinations(range(n),cand-1))
    assert all(covers(a) for a in combinations(range(n),cand))
orders=[9,10,15,27,81,243,729]
vals=[threshold(n) for n in orders]
assert '| 覆盖门槛 | '+' | '.join(map(str,vals))+' |' in src
a=[i for i in range(27) if i%9<=3]
assert len(a)==12 and 18 not in {sum(t)%27 for t in combinations(a,3)}
print('三元和   1 至 15 阶逐一检查门槛及前一档，模 27 反例成立。表中门槛为',*vals)

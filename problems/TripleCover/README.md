# 循环群中三个互异元素的和

[英文全文](output/pdf/three-critical.pdf) · [中文证明一](三的倍数.md) · [中文证明二](互素合数.md) · [幂次短证](幂次证明.md) · [Lean 证明路线](../../VERIFY.md) · [文献](references/README.md)

任取集合 $A\subseteq\mathbb Z/n\mathbb Z$，把它的每个三元素子集加起来。集合至少要有多大，才能保证所有剩余类都出现？记这个最小门槛为 $\widehat\chi(n)$。若取遍整个群仍不能覆盖，约定门槛为 $n+1$。

**已给出所有正整数 $n$ 的精确值。** [原题](lean/TripleCover.lean)只问 $3^r$ 且 $r\ge3$。推广证明覆盖 [Bajnok 命题 15](https://arxiv.org/pdf/1412.4058#page=17) 中的全部情形，得到[猜想 17](https://arxiv.org/pdf/1412.4058#page=18)要求的等式。以下均为本地研究结果，未经外部审稿，尚未认定优先权。

## 直接计算门槛

令 $e_0=9$ 当 $9\mid n$ 或 $n\in\{10,15\}$，其余情形令 $e_0=7$。取
$$
 e(n)=\max\left(\{e_0\}\cup\{n/d:d\mid n,\ d\equiv2\pmod3\}\right).
$$
则
$$
 \boxed{\displaystyle \widehat\chi(n)=1+\min\left\{n,\left\lfloor\frac{n+e(n)}3\right\rfloor\right\}.}
$$

例如模 27 时 $e=9$，答案是 13。取模 9 余数为 $0,1,2,3$ 的全部 12 个数，无法用三个互异元素凑出 18。因为要么三个余数都是 0，要么都是 3。这两种情况下三个数都被迫取遍同一类，和分别为 0 和 9（模 27）。达到 13 个元素后，所有目标都能表示。

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 15 | 27 | 81 | 243 | 729 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\widehat\chi(n)$ | 2 | 3 | 4 | 4 | 5 | 5 | 5 | 6 | 7 | 7 | 9 | 13 | 31 | 85 | 247 |

## 和原文逐项对照

对 $n\ge11$，若有模 3 余 2 的素因子，令 $p$ 为其中最小的一个。此时
$$
 \widehat\chi(n)=\frac{n}{p}\frac{p+1}{3}+
 \begin{cases}
 3 & n=p\text{ 或 }n=15,\\
 2 & n=3p\text{ 且 }p\ne5,\\
 1 & \text{其他情形}.
 \end{cases}
$$
无这样的素因子时，若 $9\mid n$，答案是 $\lfloor n/3\rfloor+4$，否则是 $\lfloor n/3\rfloor+3$。这特别给出 $\widehat\chi(3^r)=3^{r-1}+4$ 对所有 $r\ge2$ 成立，$r=2$ 单独涵盖。

| 要核对的命题 | 题面 | 证明 |
|---|---|---|
| 原定幂次族 | [PowerTarget](lean/TripleCover.lean) | [TripleCover.solved](lean/TripleCover/Answer.lean) |
| 猜想的分支公式 | [Statement17](lean/AllCritical/Statement.lean) | [TripleCover.Full.solved](lean/AllCritical/Answer.lean) |
| 所有正整数的统一公式 | [只导入 Mathlib 的 Claim](lean/CyclicReview/Question.lean) | [CyclicReview.all_orders](lean/CyclicReview/Finish.lean) |

最后一个题面用所有三元素子集的和定义覆盖，同时要求达到门槛必覆盖，少一个元素有反例。[等价证明](lean/CyclicReview/View.lean)将它与有序三元组定义相接，[数值证明](lean/CyclicReview/Arithmetic.lean)再把两个公式相接。

## 证明思路

下界用区间、投影的全原像和少量例外构造。上界对一个漏掉目标的集合，按商群中每个位置拥有的原像数分层。若三层的和在商群里缺少目标，Kneser 定理限制它们的大小。接近等号时，许多位置被迫落在同一批陪集中，剩下一个陪集可以归纳。分层提升时要单独排除重复元素。

- [幂次族短证](幂次证明.md)利用每个非平凡子群都含唯一的三阶子群，自足地得到原目标。
- [偶数与三的倍数](三的倍数.md)处理奇偶分组、每个位置三个原像和模 15 的例外。
- [与 6 互素的模数](互素合数.md)处理素数阶、一般素数大小的纤维、临界陪集及归纳。
- [英文全文](output/pdf/three-critical.pdf)按统一记号给出完整证明和小模数。附 [TeX 源码](paper/three-critical.tex)及[插图程序](paper/levels.py)。

## 独立复现

在本仓库根目录运行下列命令，环境和版本见[复核说明](../../VERIFY.md)。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

[六程序记录](verification/all-replay.txt) · [125 项定理](verification/all-roots.txt) · [有限复算](verification/all-finite.txt) · [独立题面](lean/CyclicReview/Question.lean)

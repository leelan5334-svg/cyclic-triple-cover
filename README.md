# 循环群的互异三元和

**The restricted three-critical number of a cyclic group** · 2026-12-28 复核版

取集合 $A\subseteq\mathbb Z/n\mathbb Z$，三项必须两两不同。这里给出所有 $n\ge1$ 的最小覆盖门槛和差一个元素的反例。原题的三的幂次族满足

$$
\widehat\chi(3^r)=3^{r-1}+4 \qquad(r\ge2).
$$

全阶公式及小阶约定见[中文摘要](RESULTS.md)。全阶定理与 [Bajnok 猜想 17](https://arxiv.org/abs/1412.4058) 的分支逐一对应。复核时另研究了[临界集合的结构](research/powers.md)，其中一般归约是纸笔补充。

## 阅读顺序

[中文成果摘要](RESULTS.md) · [复核记录和复现方法](VERIFY.md) · [下一步的研究价值](RESEARCH.md)

[统一公式与文献](problems/TripleCover/README.md) · [幂次短证](problems/TripleCover/幂次证明.md) · [偶数和三的倍数](problems/TripleCover/三的倍数.md) · [其余奇合数](problems/TripleCover/互素合数.md) · [英文研究稿](problems/TripleCover/output/pdf/three-critical.pdf) · [独立题面](problems/TripleCover/lean/CyclicReview/Question.lean) · [总定理](problems/TripleCover/lean/CyclicReview/Finish.lean) · [有限检算](problems/TripleCover/verification/all-finite.txt)

[轨道穷举](research/critical_orbits.py) · [结构补充](research/powers.md)

## 怎样检查

仓库根目录使用 Python 3.11 或更新版本运行下列命令。第一条仅依赖标准库。第二条需要固定版本的 Lean 4.36.0、Mathlib 和对应检查程序。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

[本轮检查记录](review/checks.txt)包含 125 项具名定理的导出指纹和 6 个检查程序对相同证明项的验收结果。[有限计算](review/computations.txt)另列。证明的范围以数学定义及实际导出的声明为准。

研究、证明整理和代码有 AI 参与。本记录不作首创性、平台验收或同行评审认定。相关出处随各篇正文列出。[依赖许可](licenses)保留原有归属。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [cyclic-triple-cover](https://github.com/leelan5334-svg/cyclic-triple-cover) · 循环群的互异三元和 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。

# 三元和文献索引

[原始下载地址、页数和 SHA-256](sources.json) · [返回题目](../README.md)

| 顺序 | 原文和公开版本 | 用途 |
|---|---|---|
| 1 | [Bajnok 的原论文](https://arxiv.org/pdf/1412.4058v1#page=17) · [arXiv](https://arxiv.org/abs/1412.4058v1) | 第 17 页命题 15 的第二种情形，第 18 页猜想 17 及有限验证范围。第 20 至 21 页对比其他分支 |
| 2 | [2017 年勘误](https://cervantes.erdospublish.org/archive/2017/udt.2017.12.issue-2/UDT.2017.2.00008/Corrigendum_to_the_h-Critical_Number_of_Finite_Abelian_Groups.pdf) · [期刊 DOI](https://doi.org/10.1515/udt-2017-0018) | 勘误首页明确指向定理 5 的陈述及定理 11 的证明。引用前人方法时应核对勘误 |
| 3 | [Han、Ren](https://arxiv.org/pdf/2610.14496v1#page=3) · [arXiv](https://arxiv.org/abs/2610.14496v1) | 第 3 页定理 1.4 和第 21 页起的证明。取 $k=3$，每个非平凡因子 $d=3^j$ 都有 $\lceil(d-1)/3\rceil/d=1/3$ |
| 4 | [DeVos](https://arxiv.org/pdf/1303.3539v1) · [arXiv](https://arxiv.org/abs/1303.3539v1) | 共 3 页。第 1 页 Kneser 定理，后文是[本地 Kneser 形式化](../lean/Composite/Kneser.lean)采用的证明思路 |
| 5 | [Chen、Huang](https://arxiv.org/pdf/2602.10402v1#page=3) · [arXiv](https://arxiv.org/abs/2602.10402v1) | 第 3 至 4 页定理 B，核对奇偶阶和长度条件 |

素数阶使用 [Dias da Silva、Hamidoune 的限制和集定理](https://doi.org/10.1112/blms/26.2.140)。[Alon、Nathanson、Ruzsa 的多项式证明](https://web.math.princeton.edu/~nalon/PDFS/anrf3.pdf)给出了另一条路线。本项目在 [Moments](../lean/AllCritical/Moments.lean)、[Coefficient](../lean/AllCritical/Coefficient.lean)、[Wedges](../lean/AllCritical/Wedges.lean) 和 [Prime](../lean/AllCritical/Prime.lean) 中核验所需结论。

相关特例还包括 [Terkel 的 $3p$ 情形](https://jacobterkel.github.io/addcomb3.html)，该文利用商层的素数阶条件。另有[限制双和集猜想 9 的反例](https://doi.org/10.5281/zenodo.25175367)，该反例针对另一项猜想。截至 2026 年 12 月 27 日，此前的公开文献检索中未找到完整的 $3^r$ 精确门槛。该记录不能排除同期成果，也不能用来认定优先权。[本项目](../README.md)已从幂次族推广到所有正整数阶。复查关键词可用 Bajnok Conjecture 17、restricted 3-critical number、three distinct elements、cyclic prime powers 和 Han Ren theorem 1.4。

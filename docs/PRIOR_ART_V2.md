# 补充文献核查：方板有界亏损、七行棋盘与固定宽度转移

**检索日：2026-12-17。** 本文补充[四行、六行及唯一性问题的核查](PRIOR_ART.md)。检索时区分三个问题：普通方板能否只损失常数枚棋子，七行棋盘的精确容量，以及固定行数时容量和最优布局数的一般结构。

**结论范围。** 本次未查到普通方板的全尺寸常数亏损下界，也未查到与本项目七行公式相同的一般结果。已有工作证明了相关的 **$3/5$ 极限密度**，并在不少具体尺寸上给出更强的构造。有限状态转移和最优值的最终加法周期性有经典先例。不能据此文断言全球首证或排除未收录的工作。

## 1. 猜想的出处与版本

本文的 $P(n,n)$ 是普通方板上半依赖集合的最大大小：每个被占格的占用邻居数至多是**实际在板内**邻居数的一半。对 $n\ge3$，角、非角边、内部的上限分别为 1、2、4。

Ionascu、Pritikin、Wright（IPW）的 [arXiv:math/0608140v1，第 5 页，Conjecture 1](https://arxiv.org/pdf/math/0608140v1#page=5) 包含两个不同的断言：

1. $P(n,n)/n^2$ 的极限为 $3/5$。
2. 存在与 $n$ 无关的常数 $C$，使 $P(n,n)\ge 3n^2/5-C$ 对每个 $n\ge1$ 成立。

第二项是**单侧下界**，不是 $P(n,n)=3n^2/5+O(1)$。本项目的方环构造针对第二项，取 $C=12/5$。第一项本身不能推出第二项，因为即使每个边长损失正比于 $n$ 的棋子，也仍可得到相同的极限。

预印本的 [Theorem 1（第 5–6 页）](https://arxiv.org/pdf/math/0608140v1#page=6) 已给出分剩余类下界。对 $n\equiv0,1,2,4\pmod5$，分别为 $3n^2/5-cn/30-C$，其中 $c=1,4,2,3$；对 $n\equiv3\pmod5$ 则已有更强的 $3n^2/5+3/5$。预印本在猜想之后还报告了 $n\le35$ 的数值验证。**改进在于对所有尺寸统一去掉线性损失**，而非逐个打破有限表格中的纪录。

版次说明：可核实[期刊版 DOI](https://doi.org/10.1080/00029890.2008.11920596)、[JSTOR 目录](https://www.jstor.org/stable/27642610)及[作者学校书目](https://csuepress.columbusstate.edu/bibliography_faculty/653/)，期刊版为 *American Mathematical Monthly* **115**(9), 820–836 (2008)。[期刊扫描件的索引文本](https://www.yumpu.com/en/document/view/42673955/k-dependence-and-domination-in-kings-graphs-columbus-state-)可对照开头及印刷页 832 的 Theorem 4；与预印本一样，后者给出四依赖极限的上界 0.608956。但所能读取的扫描文本缺中间页，校方 PDF 也未能直接取得。**本文的 Conjecture 1 编号、措辞和两个分句均仅归于 arXiv v1**，不据书目或预印本转载推断期刊版的编号、措辞完全相同。

## 2. 近期工作为何没有直接给出第二项

| 来源 | 可以核实的结论和方法 | 与普通方板的区别 |
|---|---|---|
| Joel Cruz Cabrera，2026-11-26，[Palomar 注册记录](https://data.palomar-registry.org/entries/PALOMAR-2026-11-26-000025-v1.json)及 [Lean 仓库](https://github.com/joelcanary/lattice-density-lean/tree/adc1d13eaa5744517a582f0ea95fdc5073bdd54b) | 在无限方格上，每个被占点至多有 4 个被占邻居时最大上密度恰为 $3/5$。上界使用 $4\times5$ 窗口的局部不等式及平移抵消，下界是模 5 周期图案。 | 无限图没有边和角。截取有限方块后，需满足新的边界阈值，并且仅有常数的损失预算。 |
| k-irona，[Left to Solve A101201](https://lefttosolve.com/p/oeis-a101201)，[题面 PR](https://github.com/lefttosolve2/open-math-agents/pull/69119)、[证明 PR](https://github.com/lefttosolve2/open-math-agents/pull/82575) | [Lean 证明](https://github.com/lefttosolve2/open-math-agents/blob/a9c5a7acf6e6026135da4690923dad4be51c5eef/proofs/oeis-a101201.lean#L967)使用局部整数放电证书给环面上界，周期图案加空边给下界。程序用 $n+1$ 表示边长，因此按实际边长 $N\ge2$ 写，`lower_bound` 是 $5a(N)\ge3(N-2)^2$。 | [A101201](https://oeis.org/A101201) 是方形环面，不是普通方板 [A103139](https://oeis.org/A103139)。该下界本身有线性损失。 |
| VerifyHash，2026 年 12 月，[普通板数据集 312](https://doi.org/10.5281/zenodo.25234857) | 给出 $31\times31$、$36\times36$ 分别放 580、782 枚的图案。查阅其 [36 阶棋盘](https://github.com/verifyhash/combinatorial-designs/blob/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/312-kings-half-dependence-a103139-n31-n36/sets/n36_k782.txt)，顶边局部也可见整排、空排、整排和两排近似同相交错的五行结构。 | 这些具体棋盘是重要的构造先例。未见该数据集给出能迭代到所有边长的四角衔接、内芯和总损失证明；本项目也不主张五行局部图案本身是新的。 |
| VerifyHash，[环面数据集 311](https://doi.org/10.5281/zenodo.25234841) | 例如对 $N\equiv7\pmod{10}$、$N\ge57$ 的方形环面给出达到取整上界的构造。 | 环面每格阈值都是 4；不能不检验边界就直接移至普通方板。 |

预印本 [Theorem 2(b) 与 Corollary 1](https://arxiv.org/pdf/math/0608140v1#page=7) 联系了普通方板的极限与四依赖环面极限。无限格上界也可应用于周期性平铺的环面布局。因此不应再把极限本身列作本项目的新结果。上表依据声明、证明文本或数据核对研究范围，并未在本项目内重新编译各外部 Lean 仓库。

### 构造种子的来源

独立使用的普通棋盘与嵌在方环内的芯，边界条件不同。下列两张普通棋盘均按行转为整数掩码（最低位在左），已逐格核对；不把它们列为本项目新构造。

- **17 阶普通棋盘，174 枚。** 采用 VerifyHash [数据集 299](https://doi.org/10.5281/zenodo.25234503) 的 [n17_k174.txt](https://github.com/verifyhash/combinatorial-designs/blob/main/releases/299-kings-half-dependence-a103139-n17-n25-lower-bounds/sets/n17_k174.txt)。该布局也启发了本项目的 17 阶芯（175 枚），但二者并不相同。[发布目录中的许可证](https://github.com/verifyhash/combinatorial-designs/blob/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/299-kings-half-dependence-a103139-n17-n25-lower-bounds/LICENSE)与 [DataCite 元数据](https://api.datacite.org/dois/10.5281/zenodo.25234503)均标为 MIT License。保留[上游许可原件](VERIFYHASH-LICENSE.txt)（Copyright (c) 2026 VerifyHash），此处的许可说明仅针对所引 VerifyHash 数据，不代表本文或其他来源的许可。
- **21 阶普通棋盘，266 枚。** 采用 Howard、Ionascu 与 Woolbright（2009），[*Introduction to the “Prisoners and Guards” Game*，第 17 页图 16](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=17) 标出的占格集合，核对依据为期刊提供的[图 16 源文件](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/21by21.eps)。作者在[第 16 页](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=16)还提出线性盈余 $\liminf_{n\to\infty}(P(n)-3n^2/5)/n>0$ 的可能性，未给出这一断言的证明。常数亏损下界也不能推出这个更强的断言。

## 3. 七行及一般固定高度

- [Bullington、Eroh、Winters，§6，Observation 7](https://cs.uwaterloo.ca/journals/JIS/VOL17/Eroh/eroh4.pdf#page=18) 对奇数行给出隔行全满构造，七行即 $P(7,m)\ge4m$。本项目七行的长板公式为 $P(7,m)=\lfloor(25m-3)/6\rfloor$（$m\ge15$），固定七行时密度趋于 $25/42$。固定一边和两边同时增长是不同极限；原文笼统的数量级表述不宜解读成精确极限猜想。
- [Livingston 与 Stout（1994）](https://web.eecs.umich.edu/~qstout/abs/BR94dom.html) 已将有限状态加权路径的周期性用于图乘积的支配问题。[Bouznif 等（2019）Theorem 4 和 Corollary 1](https://dmtcs.episciences.org/articles/5458/download) 引述了 Molnárová 与 Pribiš 的矩阵周期理论，给出至多一个非平凡强连通分量时的稳定性。另见[网格图二支配和罗马支配的转移矩阵方法，Proposition 1](https://dmtcs.episciences.org/articles/5482/download#page=5)。
- 本模型也能看出这种结构：在可循环的相邻列对上，把一侧邻列换成全空只会放宽中列的约束，故每个处于有向环上的状态都能经过全空列对，并从它返回。一般周期性并非新的矩阵原理。本项目用全空列作基准，直接控制各状态的分差，并把唯一性位纳入有限状态。
- 最优前驱和最优终态的选择随归一化分数表周期重复后，精确计数的转移由周期性非负整数矩阵给出。对每个剩余类取一周期的矩阵乘积，即得到常系数线性递推，因而生成函数有理。这是标准有限维线性代数推论，不能把一般原理当成首创；特定棋盘的显式周期、递推或闭式应分别核对。

## 4. 实际复查的检索式与限制

以下为补充检索的代表性原始关键词；数据库更新后结果可能变化。

| 范围 | 查询及核对 |
|---|---|
| arXiv API | `all:"king" AND all:"k-dependence"`、`all:"half-dependent" AND all:"board"`、`all:"kings" AND all:"density" AND cat:math.CO`、`all:"half domination" AND cat:math.CO`；核对题名及相关预印本。 |
| OpenAlex、Crossref、DataCite | 以 [IPW 记录](https://openalex.org/W1849334364) 查引用，检索 `"half-dependent" "kings"`、`"half-dependent" "board"`、`"Woolbright" "king graph"`、`"half domination" "kings"`；以 [Crossref 元数据](https://api.crossref.org/works/10.1080/00029890.2008.11920596) 核对期刊卷页，并查 [DataCite A103139](https://api.datacite.org/dois?query=A103139) 与 VerifyHash 仓库。 |
| GitHub、Left to Solve | 仓库关键词包括 `"kings" "Ionascu" in:readme`、`"king" "Pritikin" in:readme`、`"half-dependent" "board" in:readme`、`A103139 in:readme`、`A101201 in:readme`；另查公开 issue 和 PR 编号、题面、证明源文件。 |
| 网页与 OEIS | 组合用 `"non-toroidal" "kings" "3/5"`、`"half-dependent kings" "lower bound"`、`"Woolbright" "constant" deficit`、`"P(7,n)" "guards"`、`"25/42" "kings" graph`、`"min-plus" periodicity grid domination` 等。七行片段 `28,34,38,41,46,49,54,58,62,66` 未在 OEIS 命中；较短的后段 `49,54,58,62,66,70,74,78,82,87` 命中无关的 [A198272](https://oeis.org/A198272)。 |

部分网站和接口存在限流或访问限制。使用了公开题录、可读原文、代码说明、指定文件和已索引网页；不是对全网源代码、所有论文全文以及未公开稿件的穷举检索。若有更早的证明，宜据其实际覆盖范围修订贡献表述。

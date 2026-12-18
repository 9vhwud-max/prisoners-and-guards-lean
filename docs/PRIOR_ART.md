# 文献核查：矩形国王图上的囚犯与守卫

**检索日：2026-12-17。** 在下列公开资料中，分别检索四行和六行棋盘，均未找到适用于任意长边的容量精确公式，也未找到覆盖短边 1 至 6 的严格矩形最优布局唯一性分类。**这不是首创性证明。** 单行已有完整计数；其他宽度的若干容量、特殊棋盘及相似算法也已有文献。

## 核查的是哪一个问题？

用 $h$ 表示行数，$m$ 表示列数。边界不相接，横、竖、斜相邻。囚犯的邻格中，守卫至少与囚犯一样多。用 $P(h,m)$ 表示最多能放多少名囚犯。守卫构成国王图的半支配集，故有

$$P(h,m)=hm-\gamma_{1/2}(P_h\boxtimes P_m).$$

等式右边的 $P_k$ 是路径图。检索同时考虑最大半依赖集、最小半支配集、Woolbright 数这几种表述。唯一性限于 $1\le h<m$、$h\le 6$，按**固定坐标的囚犯格集合**区分；不分玩家颜色，不将不同的镜像布局合并。极大布局、最优对弈和一般独立集都不是这里的计数对象。

## 直接相关的结果

1. **原始缺口。** Bullington、Eroh 与 Winters 的 [*Prisoners and Guards on Rectangular Boards*](https://cs.uwaterloo.ca/journals/JIS/VOL17/Eroh/eroh4.html)（JIS 17，2014，2015 年修订）在第 2 页定义了上述 $P$。对照[期刊 PDF](https://cs.uwaterloo.ca/journals/JIS/VOL17/Eroh/eroh4.pdf)与[作者的 LaTeX 源文](https://cs.uwaterloo.ca/journals/JIS/VOL17/Eroh/eroh4.tex)，将长边记为 $m$ 后：

   | 原文 | 范围 | 已给出的结论 |
   |---|---|---|
   | 定理 1 | $m\ge2$ | $P(2,m)=m+1$，但 $m=2,4$ 时为 $m$ |
   | 定理 2、5 | 分别为 $m\ge3$、$m\ge5$ | $P(3,m)=2m$，$P(5,m)=3m$ |
   | 定理 3、4（第 4、9 页） | $m\ge4$ | $9m/4-1/2\le P(4,m)\le\lfloor(9m+5)/4\rfloor$ |
   | 定理 6（第 16 页） | $m\ge6$ | $P(6,m)\ge\lfloor11m/3\rfloor$ |

   四行下界原文**没有**取整符号；因容量为整数，可等价地向上取整。图 6 还给出四行、长度 4 至 9 的具体构造，不能把这些构造当作新发现。[第 7 节（第 18 页）](https://cs.uwaterloo.ca/journals/JIS/VOL17/Eroh/eroh4.pdf#page=18)明确询问是否存在其他最优布局；这不是一个带编号的猜想。四、六行的精确值问题来自前述界之间的缺口。

2. **更早的矩形研究。** Dunbar 等的 [*α-Domination*](https://doi.org/10.1016/S0012-365X%2899%2900131-4)（2000，[文本](https://www.academia.edu/109892941/%CE%B1_Domination)）第 5 节命题 22、24 涉及两、三行；命题 26、27 给出半支配数上界，换算为 $m\ge5$ 时 $P(4,m)\ge2m+2$、$P(6,m)\ge3m+3$。图 2 已示范四行八列的 13 守卫布局。

3. **单行并非新结果。** $m>1$ 时路径上每个顶点度为 1 或 2，半支配等价于通常的支配。Yi 的 [*Domination Value in Graphs*](https://doi.org/10.55016/ojs/cdm.v7i2.62089)（2012，[定理 5.1](https://cdm.ucalgary.ca/article/download/62089/46718/177499)）已给出路径图最小支配集数，故只有 $3\mid m$ 时唯一。另见 [OEIS A347633](https://oeis.org/A347633)。

4. **正方形与转移算法。** [Ionascu、Pritikin 与 Wright](https://arxiv.org/abs/math/0608140)研究国王图的依赖数，表 1 列出边长至 11 的正方形容量。[Howard、Ionascu 与 Woolbright](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf)研究正方形及双色博弈。Kong 的 [2026 年预印本](https://arxiv.org/abs/2612.21917v1)及[代码](https://github.com/YixiangKong/prisoners-and-guards)给出新的博弈结果；第 8 节已使用相邻两行作状态、三行检验中间行，计算边长至 10 的正方形占位多项式并列出最优布局数。**双行转移本身不应声称首创。** 本项目检验的是固定短边时整个状态向量的周期平移，从有限计算推及所有长边。

## 检索途径和可复核范围

| 平台 | 实际查询示例与核查结果 |
|---|---|
| arXiv | [API 检索](https://export.arxiv.org/api/query?search_query=all%3A%22prisoners%20and%20guards%22&max_results=100) `all:"prisoners and guards"` 返回 0801.0833 和 2612.21917。另试 `all:"half-dependent" AND all:king`、`all:"king graphs" AND all:domination`，检查相关题名和摘要。 |
| OpenAlex、Semantic Scholar | OpenAlex 以原文题名及 `"half-dependent" "king"`、`"prisoners and guards" "rectangular"` 等查找，并检查相关论文的引用列表。[原文记录](https://openalex.org/W3013730957)当时列 0 次引用；[Semantic Scholar](https://www.semanticscholar.org/paper/f499c0763dcd55a80514b5f763bdaba4f327d3fa)批量检索列 1 次，细查引用接口返回 HTTP 429。Kong 的文献表确实引用原文，说明引文计数不能排除后续工作。 |
| GitHub、GitLab | [GitHub 仓库搜索](https://api.github.com/search/repositories?q=%22prisoners%20and%20guards%22)另加 `in:readme`，并查 `"prisoners and guards" "rectangular" in:readme`、`"half-dependent" "kings" in:readme`、`A103139 in:readme`。相关命中见下文。[GitLab 项目搜索](https://gitlab.com/api/v4/projects?search=prisoners%20and%20guards)用 `prisoners and guards`、`A103139` 未返回项目。未做全站代码全文检索。 |
| OEIS | `Woolbright` 和 `"prisoners and guards"` 命中正方形 [A103139](https://oeis.org/A103139)。四行容量片段 `9,12,14,16,19,21,23,26,27` 未命中；六行片段 `14,18,22,25,29,33,36,40,44,47` 命中 [A343028](https://oeis.org/A343028) 和 [A260484](https://oeis.org/A260484)，都不涉及上述棋盘解释。 |
| 其他公开索引 | 用 [DataCite](https://api.datacite.org/dois?query=A103139) 查 `A103139`、`"half-dependent"`、`"prisoners and guards"` 及 `creators.name:VerifyHash`，与 GitHub 核对。另以原文题名、`"Woolbright number" "King"`、`"half-dependent" "rectangular"`、`"global offensive 0-alliance" "strong product"` 等检索网页；[DBLP](https://dblp.org/rec/journals/jintseq/BullingtonEW14)可核对原文书目信息。 |

另以两、四、五、六行的最优布局数检索 OEIS。按连续列数查 `1,27,1,4,1,8,17,12,49,80`、`1,36,45,4,10,56,2,6176,38`、`15,1,6,2,1,2,1,1,1,1,1,1`、`130,44,8,412,104,16,1200,256,32` 均未命中。六行仅取列数 $11,14,17,\ldots$ 时，`104,256,608,1408,3200,7168,15872` 命中 [A176662](https://oeis.org/A176662)，该条目给的是差分表解释，而非棋盘结果。

### 近期代码与数据的范围

核对了 VerifyHash 的 [GitHub 文件树快照](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases)及当中七个 A103139 目录的说明：

- [297](https://doi.org/10.5281/zenodo.25223235) 报告 $14\times14$ 的最大值；[298](https://doi.org/10.5281/zenodo.25234470)、[299](https://doi.org/10.5281/zenodo.25234503)、[300](https://doi.org/10.5281/zenodo.25234519)、[305](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/305-kings-half-dependence-a103139-n22-k291)、[306](https://doi.org/10.5281/zenodo.25234697)、[312](https://doi.org/10.5281/zenodo.25234857) 是其他**正方形**的下界。
- 同仓库 301、303、304、307、308、309、311 涉及的是**环面**；[352](https://doi.org/10.5281/zenodo.25255453) 虽为长矩形，计数的是 11、12 行国王图上的**极大独立集**。
- 另一仓库的 [Yao 报告第 3 节](https://github.com/y22t19053/verified-archival-ciphers-oeis-2026/blob/8ff7d7eb0ebf0702ad1f7be1726e3577e251ee9c/oeis/shift1_queue1_cpsat/HourlyShift1_OEIS_Queue1_CPSAT_Report.md#L47)讨论 $12\times12$。这里记录这些资料的研究范围，不代表已独立验证它们的计算。

检索受题名用词、语言、收录时差、搜索排序及接口权限限制，未覆盖私有仓库、未发表稿件或全部付费全文。投稿前应重新检索，并欢迎提供遗漏的文献和代码。

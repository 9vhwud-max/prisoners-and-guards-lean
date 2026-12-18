# 普通方板的精确值：已有计算、决策图先例与复核

**检索日：2026-12-17。** 本文区分三个问题：是否已有对任意边长成立的精确算法，哪些具体尺寸已有匹配的上下界，以及是否有不必执行指数规模搜索的通式。第一个问题的答案早已是肯定的。就本次查到的外部资料而言，**最高的普通方板精确值报告是 $P(14,14)=117$**；未找到 15 阶及以上普通方板的最优性证明，也未找到这条数列的简洁闭式。此为检索范围内的判断，不是全球优先权声明。

## 1. 哪些数字已经证明最优

问题是 [OEIS A103139](https://oeis.org/A103139)。令 $x_v$ 是格 $v$ 是否有人，$N(v)$ 为横、竖、斜向的**板内**邻格，$d_v=|N(v)|$。只对有人格要求 $2\sum_{u\in N(v)}x_u\le d_v$。下表的“已有”指本项目以外的资料；下界不等于最优值。

| 边长 | 已有结果 | 能核实到哪一步 |
|---|---|---|
| 1–11 | 依次为 1、2、6、9、15、22、28、39、49、59、73 | [IPW 预印本表 1 及其下方的整数规划](https://arxiv.org/pdf/math/0608140v1#page=10)，与 [OEIS 数表](https://oeis.org/A103139/b103139.txt)一致。 |
| 12 | 86 | Jason Yao 的[计算报告 §3](https://github.com/y22t19053/verified-archival-ciphers-oeis-2026/blob/8ff7d7eb0ebf0702ad1f7be1726e3577e251ee9c/oeis/shift1_queue1_cpsat/HourlyShift1_OEIS_Queue1_CPSAT_Report.md#L47)给出此值。另用 VerifyHash 通用校验器复算到 86。 |
| 13 | 102 | VerifyHash 297 提及配套数据集，未在该快照中找到独立目录。运行其通用精确搜索得到 102；复算步骤见[前次记录](PRIOR_ART_V3.md)。 |
| 14 | 117 | [VerifyHash 297](https://doi.org/10.5281/zenodo.25223235) 同时给出布局和精确搜索程序。此前 OEIS 注释已有下界 117。 |
| 15 | $\ge136$ | Howard、Ionascu 与 Woolbright（2009）[图 15](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=17)。本次按[图形源文件](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/15by15.eps)的填充格逐一核对了布局，不是最优性证明。 |
| 16 | $\ge154$ | [VerifyHash 298](https://doi.org/10.5281/zenodo.25234470) 改进了 OEIS 注释的 153。 |
| 17 | $\ge174$ | [VerifyHash 299](https://doi.org/10.5281/zenodo.25234503) 改进了 OEIS 注释的 173。 |
| 18 | $\ge195$ | [IPW 定理 1](https://arxiv.org/pdf/math/0608140v1#page=6) 的 $n\equiv3\pmod5$ 情形直接给出 $3(18^2+1)/5=195$。 |
| 19、20、21 | 分别 $\ge217,240,266$ | 19、20 阶来自 [299](https://doi.org/10.5281/zenodo.25234503)；21 阶来自 [HIW 图 16](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=17)。22–36 阶来源见[种子清单](PRIOR_ART_V3.md)。 |

如果新的精确计算与一个旧布局人数相同，增加的结论是**不可能再多放一人**，而不是首次构造这个人数。仅检查现有布局无法再加人证明的是极大性，不排除调整位置后得到更大的布局。

几个容易混淆的结果：

- [A101201](https://oeis.org/A101201) 规定环面相邻，非退化时每格上限都是 4；普通板边角上限却是 2 和 1。例如 [VerifyHash 301](https://doi.org/10.5281/zenodo.25234539) 的 16 阶 153、18 阶 194 是**环面**精确值，均小于上表普通板已经达到的人数。
- [Kong 的对弈研究](https://arxiv.org/abs/2612.21917)区分了最终得分差与合法最大人数。最优策略的博弈值并非 $P(n,n)$。
- 最大密度的极限与全尺寸统一亏损常数均不逐项确定最大值。前者的相关证明见[极限与边界的区别](PRIOR_ART_V2.md)。

## 2. 已有精确算法和有限表达式

**整数规划。** IPW 已将每个约束写成

$$
\sum_{u\in N(v)}x_u+\lceil d_v/2\rceil x_v\le d_v,\qquad x_v\in\{0,1\}.
$$

最大化 $\sum_v x_v$ 即得所求。该模型对任意边长有意义；写下模型不等于高效计算了任意大的棋盘。

**逐格动态规划。** [VerifyHash 297 的实现](https://github.com/verifyhash/combinatorial-designs/blob/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/297-kings-half-dependence-a103139-n14/verify_kings_half_dependence.py)按行扫描，保留最后 $2n+2$ 格的占用位。一个格子的最后一个邻居填入时，检查该格。程序将分数按二进制位平面存储，批量处理状态，并利用删除棋子不破坏合法性来剪枝。该状态空间的直接上界为 $2^{2n+2}$。这是该程序的表示规模，不是对所有算法的复杂度下界。

**按剩余容量剪枝。** Yao 的上述报告使用扫描线上的 $n+1$ 个位置，按占用情况和已放棋子的剩余容量编码。同一占用模式下，得分与各剩余容量均不差的状态支配另一状态。作者还利用上下反射，按已算过的前几行给出未完成行的松弛上界。所查[目录](https://github.com/y22t19053/verified-archival-ciphers-oeis-2026/tree/8ff7d7eb0ebf0702ad1f7be1726e3577e251ee9c/oeis/shift1_queue1_cpsat)中未见报告提及的 C++ 源文件；其[公开 Python 校验器](https://github.com/y22t19053/verified-archival-ciphers-oeis-2026/blob/8ff7d7eb0ebf0702ad1f7be1726e3577e251ee9c/oeis/shift1_queue1_cpsat/verify_hourly_shift1_cpsat.py#L267-L318)核对布局至 12 阶，CP-SAT 最优值至 6 阶，轮廓动态规划最优值至 8 阶。因此不把“校验器通过”解释成它本身已复核 12 阶上界。

**有限求和式。** 可以直接把问题归入超图独立多项式。对每个 $v$，把 $v$ 和任取的 $\lfloor d_v/2\rfloor+1$ 个邻格合成一条禁超边；所有禁超边组成集合 $E$。一个布局合法当且仅当它不完全包含任一禁超边。记 $U_F=\bigcup_{e\in F}e$，则

$$
I_n(z)=\sum_{F\subseteq E}(-1)^{|F|}z^{|U_F|}(1+z)^{n^2-|U_F|},
\qquad P(n,n)=\deg I_n(z).
$$

这是容斥：固定 $F$ 后，必须选取其并集内的格子，其余任选。对一个有违规超边的布局，其所有贡献相消。此推导是 [Trinks，定理 18](https://arxiv.org/pdf/1406.2990#page=9) 所述一般超图公式按边集重排的应用。它可以精确表示任意阶，但通常比逐格枚举更贵，不能称为快速闭式。

**整数乘积与普通矩阵。** 用足够大的幂分隔系数与指数是经典的 Kronecker 代换，参见 Harvey 的[第 2.1 节](https://arxiv.org/pdf/0712.4046#page=3)与[第 3.1 节](https://arxiv.org/pdf/0712.4046#page=7)。[数位示例程序](../scripts/digits.py)用它把合法棋盘按人数计数。设 $m=n^2$、$B=2^{m+1}$、$H=B^{m+1}$。本题应用中有两个不同的问题：

- **为何能提取目标指数？** 给 IPW 约束左端加上 $0$ 至 $d_v$ 的松弛量后，一格的数值可能高达 20，并非所有指数都能用无进位的 13 进制表示。但它与目标 $d_v$ 的差一定落在 $[-8,12]$。若各差值乘 $13^v$ 之和为零，依次模 13 和除以 13 就证明每个差值为零。固定布局后，满足目标的松弛量存在且唯一，当且仅当布局合法。
- **为何能读出计数？** 固定布局时，各松弛量至多 8，所以松弛向量到指数的映射是单射。任意一个 $H$ 进制块的系数不超过 $2^m B^m<H$，不会从低块向目标块进位。目标块内各人数的计数至多 $2^m<B$，故最高非零 $B$ 进制位的下标就是最大人数。

普通矩阵途径把每条合法转移按新增人数 $s$ 赋权 $B^s$，用整数加法与乘法汇总所有布局，得到同一目标块。直接展开巨整数只是有限表达式，不表示位复杂度小。本次实际检查了 1–7 阶的矩阵结果；直接乘积与矩阵的完整目标块在 1、2 阶分别都等于 5、6273。

## 3. 带权决策图与半板拼接有哪些先例

| 技术 | 可核实的先例 | 和本问题的联系 |
|---|---|---|
| 提取公共加数、共享等价后缀 | Vrudhula、Pedram 与 Lai，[《Edge Valued Binary Decision Diagrams》，第 4–5 页](https://mpedram.com/Papers/kluwer_evbdd_chap.pdf#page=4) | 整数函数用根常数及边权表示；相差常数的剩余函数可共享节点。不是本项目发明的表示。 |
| 点态最大值 | 同一文献[第 8 页的 Apply](https://mpedram.com/Papers/kluwer_evbdd_chap.pdf#page=8)已包括最小值和最大值。Speck、Geißer 与 Mattmüller（2018）[定义 2–6](https://speckdavid.github.io/assets/pdf/speck-etal-icaps2018.pdf#page=3)还明确给出多值变量、边权规范化与点态运算。 | 对所有固定后缀，须在同一后缀上比较两个候选分数；不能只取两者总体最优值较大的整棵子图。 |
| 前后向搜索碰面 | Speck 等[第 6 页，Bidirectional search](https://speckdavid.github.io/assets/pdf/speck-etal-icaps2018.pdf#page=6)使用前、后向两组决策图，并在相遇状态上相加路径代价。 | 双向分解是通用原理；本问题有特定的上下反射和两行接缝。 |
| 网格转移与反射 | [Mertens（2024）第 12–13 页](https://arxiv.org/pdf/2408.08053#page=12)处理包括王图在内的支配多项式，并利用反射合并状态。[Rao 与 Talon 第 6–7 页](https://arxiv.org/pdf/1810.12896#page=6)用转移矩阵处理网格二支配的边带和角。 | 这些是相关图模型的方法先例。普通支配、二支配都不等于本题按格点度数变化的半依赖条件。 |

本问题中，每一位置的字母是接缝两行的两个占用位。两行都清空不会破坏前面已满足的条件。若分数暂不计接缝两行，任何非空后缀函数在全零后缀都有有限值。因此可以把 `00` 分支的偏移提到父边，并用相对权重共享后缀。这里的符号和规范化约定与以非负成本最小化为目标的文献并不完全相同。

更具体地，令 $F_k(b,c)$ 表示从上边界开始的 $k$ 行，已检查至第 $k$ 行、指定第 $k,k+1$ 行为 $b,c$ 时，前 $k-1$ 行可达到的最多人数；不可行取 $-\infty$。对 $n\ge2$ 和 $1\le k<n$，有

$$
P(n,n)=\max_{b,c}\bigl(F_k(b,c)+|b|+|c|+F_{n-k}(c,b)\bigr).
$$

右半项是从下边界反射后的同一问题，接缝两行顺序交换。两边的行约束全部检查过，且两行只计分一次。此处**没有假定最优棋盘本身对称**。这与只用反射估计余量的剪枝不同。未在上列来源中见到将这一特定接缝关系与边权决策图结合后求出 15 阶及以上普通方板最优值的报告。

## 4. 独立小尺寸对拍及检索限制

[参考程序](../scripts/reference_square.py)只用 Python 标准库，以相邻两列为状态，按可达分数把前列集合编码为位集。它依次经过所有列，不使用带权决策图、半板反射或外部布局。端点用空哨兵表示没有邻列，同时按真实邻列数计算阈值。运行：

~~~sh
python scripts/reference_square.py --through 10
python scripts/reference_square.py --through 10 --compare path/to/square
~~~

第二行中的路径需替换为编译出的可执行文件。此次参考计算得 $1,2,6,9,15,22,28,39,49,59$；C++ 可执行文件支持的 2–10 阶逐项一致。小尺寸对拍能检查实现错误，不是更大尺寸的独立最优性证书。

补查范围包括 OEIS 的条目与数列前缀，GitHub 仓库 README、提交、公开议题、[VerifyHash 的记录库](https://github.com/verifyhash/records/blob/c19b44d660a35a4aa36a17936bae8016fa7e4021/records.json)和各发布目录，GitLab 项目名，arXiv API、OpenAlex、DataCite 和网页。使用过的检索式包括 `A103139 in:readme`、`"half-dependent" "kings" in:readme`、`"prisoners" "guards" "Ionascu" in:readme`、`all:"A103139"`、`all:"prisoners" AND all:"guards" AND all:"board"`、`"Woolbright sequence" algorithm`、`"edge-valued" "normalization"` 和 `"bidirectional" "decision diagrams"`。GitHub 未登录代码搜索接口返回 401，不能据此排除未在 README、提交或题录中出现的实现。此处未把作者的运行时间当作本机复测的性能，也不声称穷尽全部外部资料。

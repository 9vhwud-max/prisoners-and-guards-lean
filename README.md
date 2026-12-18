# 囚犯与守卫：极小 Hall 违例与两点恢复定理

**Prisoners and Guards · V15 — Minimal Hall violations and the two-request restoration law**

[第十五篇论文（16 页 PDF）](paper/circuits.pdf) · [LaTeX](paper/circuits.tex) · [Lean 证明入口](GuardStrips/CircuitCloudMove.lean) · [公理审计](scripts/Audit.lean) · [独立局部核验](scripts/circuit_twin.py)

**一般正则 Hall 若不成立，就一定有一种很具体的反例：一张与参考布局等量、不能在西北区单独加点的棋盘，删去一个旧点后，可以同时放入两个原本分别被阻塞的新点。反过来，找到这样的合法交换就能否定正则 Hall。** 这是[等价定理](GuardStrips/CircuitSlope.lean)，不是已经找到了反例。任意合法方板上的同时匹配保证也从 6 个正则请求提高到 **7 个**。

## V15：怎么看这三个位置？

棋盘坐标从 0 开始，先列后行，距离取切比雪夫距离。与修复布局 $W_n$ 比较，新增的囚犯称为新增点，删除的旧囚犯称为孔。正则请求是两个坐标深度 $u=\min(i,n-1-i)$ 都满足 $12\le u$、$2u+54\le n$ 的新增点。西北区（NW）对两个坐标本身施加同样的界。正则 Hall 要求对每张合法方板，把所有正则请求一一匹配到距离至多 2 的不同孔。项目还研究[活跃边](GuardStrips/RigidCutActive.lean)：两端必须共同影响一个可能超载的窗口。它比普通距离关系更严格。

[三点交换的精确定义](GuardStrips/CircuitSwitch.lean)限定 $n\ge20$ 且 $20\mid n$，编辑只发生在 NW。起点是一张合法等量板：新增点数与删孔数相同，至少删了 6 孔，且在 NW 任何空位单独加点都会违法。只改变三处：

1. 删掉一个在等量板和 $W_n$ 上都被占据的点 $q$。
2. 同时填入两个在两板上都空着的点 $a,b$，结果合法。
3. 在原等量板上单独插入 $a$ 或 $b$ 时，各有一个超载窗口同时看见该点和 $q$，所以两点都离 $q$ 至多 2 步。

为什么能从任意反例压缩到这里？先用既有裁剪与打包定理取得 NW 正增益编辑，再选改动总数最小的一个。它的新增点恰比孔多一个。根据下面的恢复定理，有一孔能用至多两个新增点恢复；若代价小于二，就能得到更小的正增益编辑。因此恰好撤回两点，得到等量板。若这张板还能在 NW 单独加点，就会以更少孔获利，与[最小费用定理](GuardStrips/CircuitCost.lean)矛盾。

## V15：恢复一孔最多撤掉两点，两个常数都最优

[两点恢复定理](GuardStrips/CircuitTwin.lean)不要求正增益或极小性。对任一合法 NW 编辑，只要有孔，就选 $x+y$ 最小的删孔对角线。若最左端满足 $x-y\le4$ 就取最左端，否则取最右端。在所选端点的**半径 2 内**一定能找到一个孔，恢复它只需撤掉**至多 2 个**新增点，其余孔不变。

- [120 阶反例](GuardStrips/CircuitRadius.lean)：首条删孔对角线上只有 $(23,20)$，恢复它恰需三点，其他孔离它均为 2。半径不能减到 1。
- [140 阶等量例](GuardStrips/CircuitPrices.lean)：下列五孔逐个恢复的最低代价依次为 $2,3,3,2,2$。代价上界不能减到 1。

~~~text
+ (39,31) (41,31) (38,34) (39,34) (38,36)
- (40,30) (40,32) (38,33) (38,35) (39,35)
~~~

更强的是，这张 140 阶板上，恢复任意非空真子集 $J$ 都必须撤掉至少 $|J|+1$ 个新增点。只有恢复全部五孔才能打平。论文第 8 页列出全部 32 个子集的精确费用。**这个例子有完整匹配**，否定的是“总能通过一次局部等价恢复继续缩小”的想法。

## V15：极小违例集上的匹配与占用

设 $Q$ 是正则请求子集，$N_a(Q)$ 是活跃邻孔集，$b=|N_a(Q)|$。这部分结论适用于任意合法方板，$n\ge20$。

| 结论 | Lean |
|---|---|
| 非空割至少两个活跃孔。不含标记时两个请求就能取等。 | [CircuitBlockDegree](GuardStrips/CircuitBlockDegree.lean) |
| 含标记且至多四点的割满足 $b\ge\lvert Q\rvert+1$；在极小违例集内，它与补集至少共享两孔。五点等量例含三个标记，说明阈值最优。 | [CircuitBlock](GuardStrips/CircuitBlock.lean) |
| 任意七个请求同时可匹配；极小违例集的每个标记请求周围 18 步内至少有七个活跃邻孔。 | [CircuitSeven](GuardStrips/CircuitSeven.lean) |
| $\,\lvert Q\rvert\le b+\max(0,b-6)$。亏损 $s>0$ 至少需要 $6+s$ 孔和 $6+2s$ 请求。 | [CircuitSlope](GuardStrips/CircuitSlope.lean) |

标记指[原有的 33 类例外相位](GuardStrips/WingResidual.lean)。在极小违例集里，每个孔都被共享。任选一个未匹配根，其余请求的匹配恰好用光所有孔。在[交替树](GuardStrips/CircuitTree.lean)中，设 $B_i$ 是深度至多 $i$ 的请求，$S_i$ 是第 $i$ 层，则

$$
|N_a(B_i)|-|B_i|=|S_{i+1}|-1.
$$

这正是保留该前缀和其邻孔的合法编辑相对参考板的亏损。还可以把不触及外部孔的下一层请求全部纳入前缀，[只按真正接触外部的点计费](GuardStrips/CircuitTreeReverse.lean)。以标记请求为根时，前两步分别至少到达 3、5 个请求。在最小正增益编辑中，跨 $t\ge2$ 个周期的[两端均标记的碰撞](GuardStrips/CircuitTreeBlock.lean)至少需要 $3t+5$ 个请求。

## V15：首个获利预算的刚性

固定一个确实允许 NW 正增益的阶数，令 $h$ 为获利所需的最少删孔数。以下都是**条件结论**，并不假定已找到这样的阶数。

- 恰删 $h$ 孔的任何合法编辑至多多放一个囚犯；多删 $t$ 孔至多多放 $1+t$ 个。恰删 $h$ 孔时，任取至多 $h$ 个新增点都能[同时活跃匹配](GuardStrips/CircuitSuper.lean)。
- [模板空位的距离二图恰好需要五色](GuardStrips/CircuitCloudColor.lean)。同色可单独插入的点也能同时插入。因此恰删 $h$ 孔的板 $g$ 上，可单独填入的 NW 模板空位至多有 $5(P(W_n)+1-P(g))$ 个。
- 从最小正增益编辑撤掉任一请求，再选合法替代点，连原位置在内有 [1 至 5 种选择](GuardStrips/CircuitRigidity.lean)。所有选择两两相距至多 2。至少两个请求各自[至多只有 4 种选择](GuardStrips/CircuitCloudMove.lean)。

## V15：复现与未决问题

~~~bash
lake build
lake env lean scripts/Audit.lean
python -B scripts/verify.py
python -B scripts/circuit_block.py --search
python -B scripts/circuit.py
python -B scripts/circuit_twin.py
~~~

Python 3.10+，新增脚本只用标准库。独立核验分别覆盖 658,068 个四孔搜索状态、3,134,948 次六孔搜索访问，以及 335,417 个首孔局部布局（其中 53 个需要检查第二孔）。Lean 不读取这些搜索结果。本版新增 204 条公开声明的审计，累计 1,165 条；其中 697 条依赖链含原生计算，未发现 `sorryAx`。首次构建会执行有限枚举，耗时高于增量构建。

**还没排除的是饱和等量板上的三点交换。** 下一步可在同一张等量板上同时检查两个超载窗口、恢复孔和两组受限替代点，而不是要求所有等量板都能局部缩小。一般正则 Hall 及一般方板最优线性系数 $1/5$ 仍未在本项目中证明。[已有等价定理](GuardStrips/RegularHall.lean)还要求存在距最优值 $o(n)$、距模板 $o(n^2)$ 个位置的合法布局序列。下文保留历史版本及当时结论。

---

## V14 存档：多层折叠、相位重分配与线性费用缺口

**Prisoners and Guards · V14 — Multiple folds, phase transport and a linear price gap**

[第十四篇论文（13 页 PDF）](paper/layers.pdf) · [LaTeX](paper/layers.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [精确分层求解器](scripts/layer.py)

**上一版的五点冲突恰好需要两层，且不必多删一个孔。但这种分法不能推广到所有正则请求集。** 在一张 140 阶合法棋盘上，六个请求有九个活跃邻孔。即使允许任意多层、任意有理权重、从整个周期模板重新选孔，覆盖六个请求的最低删除费用仍是 **10**。原板上这六个请求有完整匹配，所以这是否定一种证明方案，不是否定正则 Hall。

## V14：哪些费用可以重分配？

比较合法棋盘与修复布局 $W_n$。把选定的正则请求及其活跃邻孔保留下来，按项目既有方法变换到西北角。把对角平移 $(10,10)$ 的轨道称为相位，记为 $\pi(x,y)=(x-y,y\bmod 10)$。每层在模板上插入若干相位、删除若干相位；同层新增相位不能重复，受影响的窗口都必须合法。

- **精确分层**：每个实际新增点和删孔恰好使用一次。若只给各删孔相位设置容量，也允许剩余额度。
- **固定支持**：只用原来的删孔相位，可以跨层复用，每用一次付一次费用。
- **自由选孔**：可以改删模板上其他原本被占据的相位，仍逐次计费。新增请求的相位和重数不变。
- **分数层**：取任意正整数 $k$，每个新增相位必须覆盖至少原重数的 $k$ 倍，费用为总删除次数除以 $k$。这等价于允许有限个有理权重的层。

| 实例 | 请求 / 活跃孔 | 精确分层 | 固定支持最低费用 | 自由选孔最低费用 |
|---|---:|---:|---:|---:|
| V13 的 small、marked、paid、sharp | 分别为 4/4、10/10、2/4、5/8 | 均恰好 2 层 | — | — |
| chain，120 阶 | 4/9 | 不可行 | 10 | 9 |
| winding，140 阶 | 6/9 | 不可行 | 10 | 10 |
| twist，140 阶 | 6/9 | 不可行 | 10 | 10 |

表中费用均为分数层下界，并有整数层达到。横线表示本表不列该项。所有实例在原板上均能匹配。

## V14：从五点冲突到四请求最小障碍

[染色定理](GuardStrips/LayerExampleActive.lean)要求活跃边两端同色、非零周期平移后的碰撞两端异色。每个颜色类可独立折叠。V13 的四个例子都只需沿 $x=22$ 分开：左侧 $x<22$，右侧 $x\ge22$。在 [sharp](GuardStrips/LayerExample.lean) 中，两层分别处理 1 和 4 个请求、2 和 6 个孔。另有[任意多条缓冲带的分层定理](GuardStrips/LayerExampleBands.lean)。

反过来，若合法西北角编辑无法精确分层，则某一活跃连通分量内有跨 $t\ge1$ 个周期的碰撞。连接它们的最短活跃路径至少有 $6t$ 条边，分量内至少有 $3t+1$ 个请求。见[势函数证明](GuardStrips/LayerPace.lean)和[独立的四步证明](GuardStrips/LayerSix.lean)。因此每个分量至多三个请求时必可分层。[四请求、六条边的下界均可取等](GuardStrips/LayerSixSharp.lean)。

[chain](GuardStrips/LayerChain.lean) 中，相邻两个请求都必须消费它们之间的共享孔，但首尾不能同层。四个请求只对应三个共享孔，分数分层也无法遵守各相位容量。设总删除次数为 $M$，其中使用原支持之外相位的次数为 $J$，则

$$
M\ge 9k,\qquad M+J\ge 10k.
$$

[固定支持](GuardStrips/LayerDual.lean)时费用恰为 10。[允许换孔](GuardStrips/LayerSwap.lean)后，仅将 $(17,17)$ 换成 $(17,16)$，便能在一层中以 9 个孔保留全部四点。这个交换只发生在周期证明中，不改变原棋盘。

## V14：同时击破两种方案的六请求实例

从 $W_{140}$ 出发，按下列坐标插入和删除。第一、二行按列给出原板上的活跃匹配；第三行是另外三个活跃孔。

~~~text
+ (29,27) (31,28) (34,31) (36,32) (38,34) (39,37)
- (28,28) (30,28) (34,32) (37,33) (38,35) (39,38)
- (30,27) (32,29) (35,31)
~~~

[twist](GuardStrips/LayerTwist.lean) 的首尾请求同相位，九个删孔却各不相同，故 V13 的单层折叠至少损失一点而没有重复删除节省。[winding](GuardStrips/LayerWinding.lean) 有同一组请求，但恰有一次重复删除，单层方案反而成功。

为什么自由选孔也不够？给六个请求依次定价 $(2,2,2,1,1,2)$。[三组局部窗口不等式](GuardStrips/LayerWindingPrice.lean)证明每层的删除次数至少等于它覆盖的请求总价。首尾同相位仍要覆盖两次，最低总价为 10，两层按 $8+2$ 达到。[两种检验在 twist 同一个割上都失败](GuardStrips/LayerGap.lean)，包括先剪枝、再打包的版本。

**缺口不是常数。** 对每个 $m\ge1$，在 $n=140+2800m$ 的棋盘上分开放置 $m$ 份 twist。所有 $6m$ 个请求都能匹配，全部 $9m$ 个孔都是活跃邻孔。即使允许把不同副本的请求混合分层，最低自由选孔费用仍为 $10m$。故不存在适用于所有这类割的 $o(n)$ 额外额度。见[相位重数缩放](GuardStrips/LayerScale.lean)、[活跃匹配迁移](GuardStrips/LayerRepeatActive.lean)和[线性缺口定理](GuardStrips/LayerLinear.lean)。这条线性下界针对必须覆盖全部请求的方案，不针对允许舍弃请求的单层检验，更不是棋盘最优值的线性项。

## V14：距离正则 Hall 还差什么？

[逐层容量与平移匹配](GuardStrips/LayerPrice.lean)和[任意相位费用下界](GuardStrips/LayerFund.lean)把证明接回[普通棋盘的活跃割](GuardStrips/LayerHall.lean)。若每个子割都能用单层抵扣或自由选孔中的一种在预算内通过，就得到原板上的活跃匹配。但相位匹配本身不等于原板匹配。

下一步应利用极小违例集的必要条件 $|N_a(Q)|=|Q|-1$，而不是再要求所有割都能分层。上述六请求例有三个孔的余量，不能作为 Hall 反例。**一般正则 Hall 和一般方板最优线性系数 $1/5$ 都没有在本版中证明。** 项目的[已有等价定理](GuardStrips/RegularHall.lean)还要求存在与最优值相差 $o(n)$、与模板相差 $o(n^2)$ 个位置的合法布局序列。

## V14：复现

~~~bash
lake build
lake env lean scripts/Audit.lean
python -B scripts/verify.py
python -B scripts/layer.py --example sharp --layers 2
python -B scripts/layer.py --example chain --fractional --pooled --free-pooled
python -B scripts/layer.py --example twist --fractional --pooled --free-pooled
~~~

Python 3.10+，只使用标准库。也支持 `--file board.txt` 和 `--subset-file points.json`，格式与 [fold_loss.py](scripts/fold_loss.py) 相同。每次验证一个割，不是所有子割。`layers.minimum` 为 `null` 表示逐相位容量下无解；两个 pooled 模式优化删除费用而非层数。分数解使用有理数并核验对偶证书。搜索超过限制会报错，不把超时算作无解。

Lean 审计共 961 条声明，其中 569 条的依赖链含原生计算，未发现 `sorryAx`。Python 搜索结果不是 Lean 的证明前提。下文保留历史版本及当时的结论。

---

## V13 存档：对角折叠、周期匹配与五点冲突

**Prisoners and Guards · V13 — Diagonal folds, periodic Hall matchings and a sharp five-site obstruction**

[第十三篇论文（11 页 PDF）](paper/diagonal-folds.pdf) · [LaTeX](paper/diagonal-folds.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [反例复核](scripts/fold_example.py) · [精确折叠求解器](scripts/fold_loss.py)

**重复删除不一定能抵消对角碰撞的损失。** 两个 120 阶合法实例都恰好有足够的活跃孔，原板上所有请求均可匹配，但重复删除节省为零，折叠后必须且只需舍弃一个新增点。这否定了对任意请求集都能完全抵扣的猜想，**并不否定正则 Hall**。本版同时证明了任意带宽、固定周期的精确最优值及逐点匹配定理。

## V13：任意带宽的周期问题已解决

在棋盘内区，每个囚犯至多有四个王步囚犯邻居。取项目的[西北角模板](GuardStrips/CornerNormalTemplate.lean) $T$，规定布局在平移 $(10,10)$ 下不变，在 $|x-y|>w$ 的带外与 $T$ 一致。半宽 $w$ 可为任意非负整数。只统计带内一个周期，即 $12\le\min(x,y)<22$ 的部分。

| 半宽 $w$ | 0 | 1 | 2 | 3 | $w\ge4$ |
|---|---:|---:|---:|---:|---:|
| 每周期最大人数 | 6 | 18 | 29 | 42 | $12w+5$ |

[exact_period](GuardStrips/FoldFormula.lean) 同时证明上界与模板取等。这不是自由边界条带或任意周期的结论。

[phase_matching](GuardStrips/FoldQuotient.lean) 证明相位之间的 Hall 匹配；[equivariant](GuardStrips/FoldLift.lean) 把它提升为实际位置之间的单射。每个相对于模板的新增点 $p$ 都可分到不同的缺失点 $F(p)$，距离至多 2，并满足 $F(p+(10k,10k))=F(p)+(10k,10k)$。Lean 在自然数象限上要求源点两坐标均至少为 2，避免向负坐标越界。

## V13：一般正则 Hall 还差哪一步？

对普通 $n\times n$ 方板，比较合法布局与修复布局 $W_n$。正则请求是两个坐标深度 $u$ 都满足 $12\le u,\ 2u+54\le n$ 的新增点，深度为 $\min(x,n-1-x)$。给定一组正则请求 $Q$，只保留它们和活跃邻孔 $N_a(Q)$，再把各角区变换到西北角。在这个编辑中，把同一对角平移轨道记为相位 $\pi(x,y)=(x-y,y\bmod 10)$。

- 重复删除的节省量为 $S=|H|-|\pi H|$，其中 $H$ 是变换后的删除点集。
- 每个新增相位最多保留一次，删除相位全部生效。在折叠图案仍合法的前提下，舍弃新增点的最少数量记为 $L_{\min}$。

由[两端仅删除的重复放置](GuardStrips/FoldLegal.lean)、[精确计费](GuardStrips/FoldCount.lean)和 [V12 的严格线性上界](GuardStrips/TraceSquare.lean)，得到[任意活跃割的不等式](GuardStrips/FoldHall.lean)：

$$
|Q|-|N_a(Q)|\le L_{\min}-S.
$$

因此，真正的极小违例必有 $L_{\min}\ge S+1$，反向不成立。对净增益为 $\Delta>0$ 的西北角编辑，还必须存在至少 $\lceil(\Delta+S)/2\rceil$ 对[端点互异的几何碰撞](GuardStrips/FoldPacking.lean)。一般方板的正则 Hall 和线性系数 $1/5$ 尚未证明。非周期板上，相位匹配选中的孔未必恰好在需要的那次平移中被删去。

## V13：四张可复核的 120 阶棋盘

| 测试 | 请求 | 活跃邻孔 | 节省 $S$ | 最小损失 | 结论 |
|---|---:|---:|---:|---:|---|
| small | 4 | 4 | 0 | 1 | [不能完全抵扣](GuardStrips/FoldExamplePack.lean) |
| marked | 10 | 10 | 0 | 1 | 含六个标记请求，仍不能完全抵扣 |
| paid | 2 | 4 | 1 | 1 | [重复删除恰好抵扣](GuardStrips/FoldExample.lean) |
| sharp | 5 | 8 | 0 | 1 | [五点同时保留才冲突](GuardStrips/FoldSharp.lean) |

四张原板均有完整活跃匹配。例如 small 从 $W_{120}$ 出发，按下列两行依次插入、删除；同一列就是一个有效配对：

~~~text
+ (16,23) (16,25) (26,29) (26,31)
- (15,24) (17,24) (25,30) (27,30)
~~~

折叠把 $(26,31)$ 平移到 $(16,21)$，使 $(15,22)$ 的闭窗口内有六名囚犯。舍弃 $(16,23)$ 即可恢复整个周期图案的合法性。

**为什么检测两两碰撞还不够？** 模板中任一完整的 $3\times3$ 窗口至少有[四个原占用点](GuardStrips/FoldFloor.lean)。因此一个不可行保留集总含一个至多五点的不可行子集。最小损失正好是命中所有这些冲突集合所需的最少删除次数。[rank_five](GuardStrips/FoldFive.lean) 证明上界，sharp 证明五不能改成四。

## V13：复现

~~~bash
lake build
lake env lean scripts/Audit.lean
python -B scripts/verify.py
python -B scripts/fold_loss.py
python -B scripts/fold_loss.py --example sharp --conflicts
python -B scripts/fold_loss.py --example small --subset '[[16,23],[26,31]]'
~~~

求解器也接受 `--file board.txt` 和可选的 `--subset-file points.json`。方板用 01 或点井号，子集为零基坐标数组。默认计算全部正则请求形成的**一个割**，不是所有子割。超出搜索上限时会报错，不返回未经证明的最优值。Python 只使用标准库，独立于 Lean 证明。

V13 审计 838 条声明，490 条的依赖链含原生计算，未发现 `sorryAx`。下面保留历史版本及其当时的问题状态。

---

## V12 存档：方板线性上界与正则 Hall 的对角平移判据

**Prisoners and Guards · V12 — A strict boundary bound and a diagonal Hall criterion**

[第十二篇论文（10 页 PDF）](paper/pressure.pdf) · [LaTeX](paper/pressure.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [方向通量证书](scripts/pressure.py) · [有符号窗口证书](scripts/cost_flow.py)

**一般正则 Hall 仍未判定。** 本版证明了不限制请求总数的新匹配定理，特别地，正则 Hall 对所有 $20\le n\le93$ 的合法布局成立。关键是先严格改进一般方板的线性上界，再利用增益为整数这一点排除整类违例。

## V12：怎样判断一组请求必能同时匹配？

在普通 $n\times n$ 棋盘上，囚犯的板内王步邻格中至多一半是囚犯。记最大人数为 $P_n$。取 $n\ge20$，比较任意合法布局 $f$ 与项目的修复布局 $W_n$。用零基坐标，记 $\ell(x)=\min(x,n-1-x)$，深度向量 $L(p)=(\ell(x),\ell(y))$。按 $2x\ge n$ 和 $2y\ge n$ 的真假划分四个角区。

- 正则请求是 $f\setminus W_n$ 中两个深度 $u$ 都满足 $12\le u$ 且 $2u+54\le n$ 的点。孔是 $W_n\setminus f$ 中的点。正则 Hall 要求每个正则请求能分到不同的孔，切比雪夫距离不超过 2。
- 只在选定的正则请求之间建一张**碰撞图**。同角区的两个请求，若能按某种顺序记成 $a,p$，使下式对某个正整数 $k$ 成立，就连边：

$$
\big\|L(a)-L(p)-(10k,10k)\big\|_\infty\le 2.
$$

**没有碰撞边，就能同时匹配**，而且只需使用 V11 定义的活跃边。不限制其余请求和孔的位置。反过来，极小活跃 Hall 违例集必在同一个角区，并且包含碰撞边。有碰撞不等于有违例。

| 直接推论 | 证明 |
|---|---|
| 每个角区任选一个坐标，只要选中请求在该坐标的深度落在连续 8 层内，就能匹配；另一坐标不限。更一般地，排除两个深度同步增加至少 8 即可。 | [strip、matching](GuardStrips/TraceHall.lean) |
| $20\le n\le93$ 时所有正则请求的深度都在 12 至 19 内，故完整正则 Hall 成立。 | [finite](GuardStrips/TraceHall.lean) |
| 碰撞图的任一顶点覆盖大小都是活跃匹配亏损的上界。 | [cover、collision](GuardStrips/TraceHall.lean) |
| 对任意 $n\ge20$，即使不排除碰撞，活跃亏损也至多为 $\lfloor(7901n+284670)/39520\rfloor$；代码保留模 20 的更精确版本。 | [cut、active_defect、debt](GuardStrips/TraceCut.lean) |

## V12：为什么很小的系数改进能排除整个反例族？

对一切 $n\ge2$，不对最优布局作结构假设，[square_upper](GuardStrips/TraceSquare.lean) 给出

$$
39520P_n\le23712n^2+15805n+15934,\qquad
\limsup_{n\to\infty}\frac{P_n-3n^2/5}{n}
\le\frac{3161}{7904}=\frac25-\frac{3}{39520}.
$$

旧上界 $5P_n\le3n^2+2n$ 仍可取最小值使用。新界从 $n=5312$ 起严格压低旧式右端，取整后未必每阶都多省一人。既有构造仍给出 $5P_n\ge3n^2+n-34$（$n\ge20$）。目标系数 $1/5$ 尚未证明。

1. [周期延拓](GuardStrips/AnchorSeam.lean)后，保留原棋盘的[边界占用上限](GuardStrips/Anchor.lean)。把密度证书按反射、转置和两个子窗求和，得到[总亏损恒等式](GuardStrips/CostBalance.lean)。
2. [局部整数证书](GuardStrips/PressureProof.lean)约束通量的变化和转置后的总和。沿周期的两条弧分别求和，两条垂直接缝迫使[总亏损至少线性增长](GuardStrips/TraceFlux.lean)。这一步不依赖正则 Hall。
3. 对角区内的正则编辑，若相邻放置间距为 $(10d,10d)$，且不同副本的新增点都相距超过 2，就能在奇数阶大方板[四角同时重复放置](GuardStrips/TraceRepeat.lean)。删除点允许重叠。单份净增益 $\Delta$ 满足 [7904 倍增益至多为 7901d](GuardStrips/TraceRate.lean)。当 $d=1$ 时，旧界只排除增益大于 1；新界排除了增益 1 本身。
4. 极小违例集可[裁剪成净增益为 1 的编辑](GuardStrips/RigidCutActive.lean)。若无碰撞，恰能按 $d=1$ 重复放置，矛盾。剩下的问题是：当不同副本的新增点落入同一王步窗口时，怎样控制由此造成的损失？

**另一条路线的限制。** 两个有符号多重集证书覆盖宽高均不超过 6 且不是 $6\times6$ 的 35 种正尺寸，排除了指定形式的平移不变局部势在所有正则角区窗口上同时取等。[宽至 6、高至 5](GuardStrips/CostObstruction.lean) · [宽至 5、高至 6](GuardStrips/CostTall.lean)。它们不是棋盘反例。

## V12：复现

~~~bash
lake build
lake env lean scripts/Audit.lean
python -B scripts/verify.py
# 单独重算两套新证书：
python -B scripts/pressure.py
python -B scripts/cost_flow.py
~~~

首次构建包含大型有限验证。Python 复核只用标准库；方向通量检查覆盖 13,334 个低代价瓦片、5,326 个过渡，其中 3,397 个为零代价。Lean 审计 723 条声明，428 条的依赖链使用原生求值，未发现 `sorryAx`。下方保留旧版本的原始结论、问题状态与当时的审计数字。

---

## V11 存档：共享孔位的局部障碍与六请求定理

**Prisoners and Guards · V11 — When shared holes cannot be split**

[第十一篇论文（14 页 PDF）](paper/shared-holes.pdf) · [LaTeX](paper/shared-holes.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [有限实例](scripts/fork_check.py) · [局部搜索](scripts/cluster.py)

在普通 $n\times n$ 棋盘上，每个囚犯的板内王步邻格中，囚犯不能超过一半。记合法布局 $f$ 的人数为 $P(f)$，最大值为 $P_n$。目标是

$$
P_n\stackrel{?}{=}\frac35 n^2+\frac15 n+o(n).
$$

**本版证明任意六个正则请求可同时匹配，比 V10 多两个。** 同时给出一张 120 阶棋盘，否定“两个相连且无法在任一侧恢复的普通共享孔足以推出 Hall 违例”。这张板满足 Hall。一般正则 Hall 与无条件的 $1/5$ 仍未解决；已知界仍为 $3n^2+n-34\le5P_n\le3n^2+2n$（$n\ge20$）。

## V11：怎样从局部超额排除六个请求的违例？

以修复布局 $W_n$ 为参考，记新增点 $E=f\setminus W_n$、缺失点（孔）$H=W_n\setminus f$。坐标从 0 开始，$\ell(z)=\min(z,n-1-z)$，偏移 $\delta(x,y)=\ell(x)-\ell(y)$。两个坐标都满足 $\ell(z)\ge12$、$2\ell(z)+54\le n$ 的新增点是正则请求。每个请求可与切比雪夫距离不超过 2 的孔匹配，最少未匹配数为 $D_*$。

更严格的**活跃边**要求：存在一个在 $f\cup W_n$ 中被占用且超额的中心，其闭王步窗口包含这两个端点；若中心是新增点或孔，它必须等于对应端点。检查某一张板时，活跃图亏损和距离图亏损不一定相同。

| 结论 | 适用范围 | Lean 证明 |
|---|---|---|
| 任意至多 6 个正则请求有不同的活跃邻孔 | 不限制其他改动，也不限制棋盘上请求总数 | [match_six、seven](GuardStrips/ClusterSix.lean) |
| 极小活跃违例集内每个标记请求，在半径 10、14 内分别至少看到 5、6 个属于该集邻域的孔 | 标记是 V9 的 33 种例外类型；每个极小违例集至少含一个 | [crowded_cut](GuardStrips/ClusterCircuit.lean) · [six_local](GuardStrips/ClusterSix.lean) |
| 最小增益编辑至少改动 13 格 | 对正则反例归一化后，在同阶西北角增益布局中最小化修改数 | [thirteen](GuardStrips/ClusterSix.lean) |

关键是**反向严格扩张**：在极小活跃违例集 $Q$ 中，任取非空 $J\subseteq N(Q)$，触碰它的请求数严格大于 $|J|$。否则删掉这些请求，剩下的真子集仍会违例。搜索从一个标记请求出发：窗口超额就分支寻找新孔；已知孔的已知邻接请求不足，就用反向扩张寻找新请求。若内半径 $d$ 已有 $b$ 孔，而外半径 $d+4$ 没有第 $b+1$ 孔，中间空环保证分支不会漏掉实际改动。

[搜索定义](GuardStrips/ClusterSearch.lean) · [局部到全局的证明](GuardStrips/ClusterSound.lean) · [预算 4](GuardStrips/ClusterCheck.lean) · [预算 5](GuardStrips/ClusterSixTest.lean)。Lean 分别验证了两档全部根型；另一个 Python 实现逐根去重，合计访问 240,962 和 2,530,402 个状态。数字是实现计数，并非枚举这么多张方板。

## V11：无法消除的共享集合必须满足什么？

若正则 Hall 有反例，可取同阶修改数最少的西北角增益板，称为规范板。它恰好增益 1。任何非平凡的合法撤销，都必须比恢复的孔数多丢掉至少一个新增点。这条严格不等式有以下后果。

1. **保留真实的必要冲突。** 在各超额窗口内分别给新增点和孔设置可豁免子集。保留未豁免端点之间的全部边，再对仍允许这种逐窗证明的活跃子图最小化边数。共享孔仍非空，总需求恰比容量多 1，真子集不超额。每条必要边有一个固定窗口，两个端点分别加回各自的豁免板都会超额；非中心端点对应的加回前邻居数恰达上限。[局部必要边](GuardStrips/FrostSharp.lean) · [精确饱和](GuardStrips/FrostTight.lean) · [共享集](GuardStrips/FrostShare.lean)
2. **单孔阻塞。** 对规范板上任一孔，要么它在原布局中已有至少 6 个占用邻格，要么单独恢复它会出现两个不同的超额中心和两个不同请求，中心对请求的可见性矩阵为二阶单位矩阵。[crossed](GuardStrips/FrostCross.lean)
3. **双向强迫链。** 将新增点任意非平凡二分。每侧只保留自己的新增点，恢复该侧不触碰的孔，再试着恢复共享孔 $S$ 的子集 $T_i$。只要两张子板都合法，便有 $|T_0|+|T_1|\le |S|-1$，两侧重复恢复也照计两次。[deficit](GuardStrips/ForkLocal.lean)

在某一侧、某个窗口中，取恢复后恰使它超额的极小共享孔集。任取其中一对不同的孔（单孔集用自环），禁止二者都在这一侧恢复。若 $x$ 在该侧恢复，就强迫 $y$ 在另一侧恢复。**对规范板，每一种取对方式都必须出现某个孔的两种选择互相推出。** 对一般合法板，能把所有共享孔分给两侧合法恢复，当且仅当存在一种取对方式没有这种矛盾。[路径证明](GuardStrips/ForkPath.lean) · [精确二择一](GuardStrips/ForkCycle.lean)

**单侧预留定理：另一侧的偏移可任意。** 若第一侧全在 $[-3,3]$，删去偏移 $[-4,5]$ 以外的共享孔后，规范板的矛盾仍存在。若第一侧全在 $[4,8]$，则可只保留 $[2,10]$ 且非特殊相位的孔。若第一侧全在两岸，可删去任一普通桥点；满足分量分离条件时可同时删去多个。[reserve、central、interface、avoid_one](GuardStrips/ForkReserve.lean)

## V11：一张否定逆命题的 120 阶棋盘

从 $W_{120}$ 出发，仅作下列改动，其余全不动：

~~~text
+ (24,16) (26,16)
- (22,14) (25,15) (27,15) (22,17) (25,17) (27,17)
~~~

两个普通共享孔 $q=(25,15)$、$t=(25,17)$ 都看见四个未改动的囚犯和两个新增点。哪怕只保留一个新增点，恢复任一孔都会使它有五个占用邻格。两个孔还通过同一右翼请求相连。在任何非平凡二分和任意安全图中，这两个孔都形成双向自环。然而 $(24,16)\mapsto q$、$(26,16)\mapsto t$ 就是合法的活跃匹配。人数从 8,659 减为 8,655，并无增益。

这表明**恢复孔位比匹配请求要求更强**。一般的双侧恢复后，若活跃亏损仍超过中心六线请求数，必有两个相连的普通孔在两侧都被锁住；不同孔在相反两侧的阻塞中心不可能相同。同孔同中心只可能发生在孔本身。这些是必要条件，不能反过来用。

[两侧计费](GuardStrips/ThawCut.lean) · [中心分离](GuardStrips/ThawSeparation.lean) · [必要条件](GuardStrips/ThawLock.lean) · [整板验证](GuardStrips/ForkExample.lean) · [连通性](GuardStrips/ThawExample.lean) · [逆命题反例](GuardStrips/ForkFinal.lean)

## V11：线性系数与复现

若二分时两侧共同保留为缺失的孔有 $b$ 个，则原图亏损至多为 $b$ 加两张子板的亏损。可递归二分，直到每个叶子的请求不超过 6 个或全属于同一已解决区域。令 $B$ 为树上各次重复计费之和，$A$ 为 $|\delta|>17$ 的新增点数，已证

$$
D_*\le B,\qquad [P(f)-P(W_n)-B-10920]_+^2\le 9984A.
$$

也可把 $B$ 换成 V10 价格与新版局部计费的较小者。新版只计入通过旧测试且半径 10、14 分别至少有 5、6 孔的请求。若存在仅损失 $o(n)$ 的近优序列，满足 $A=o(n^2)$ 且 $B=o(n)$，则线性系数为 $1/5$。**尚未证明这种序列存在。** 即便以后证明普遍正则 Hall，这条路线仍要处理面积条件。[树的计费](GuardStrips/ForkTree.lean) · [渐近结论](GuardStrips/ForkRate.lean) · [改进局部界](GuardStrips/ClusterSix.lean)

~~~bash
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/count_six.py
python scripts/cluster.py 4
python scripts/cluster.py 5
python scripts/fork_check.py --detail
python scripts/fork_check.py 240 --family ribbons --boundary 3
~~~

首次构建会重算较大的有限证书，尤其是预算 5，可能需要十多分钟。Python 脚本使用标准库，可用 `python scripts/fork_check.py 120 --file board.txt --boundary 8` 读入 120 行方板（01 或点井号）。脚本固定每个极小集的首对端点，不穷举所有取对；输出的 `charged` 是上界中的计费，不是实际亏损。V11 审计 663 条声明，401 条的依赖链包含原生求值，未发现 `sorryAx`。以下保留历史版本的结论和当时的审计数字。

---

## V10 存档：桥点预留、交替路径与正则 Hall 亏损

**Prisoners and Guards · V10 — Bridge reservations and Hall rigidity**

[第十篇论文（13 页 PDF）](paper/reservations.pdf) · [LaTeX](paper/reservations.tex) · [Lean 入口](GuardStrips.lean) · [定理审计](scripts/Audit.lean) · [匹配复算](scripts/drain.py)

在普通 $n\times n$ 棋盘上，每个囚犯的板内王步邻格中，囚犯不能超过一半。记合法布局 $f$ 的人数为 $P(f)$，最大值为 $P_n$。我们研究

$$
P_n\stackrel{?}{=}\frac35 n^2+\frac15 n+o(n).
$$

**V10 证明了中心七条线的独立匹配，并解决了一类任意多个桥点同时争用的问题。** 无中心六线请求时，每个右翼连通分量可以有任意多个特殊桥点，以及至多一个普通桥点，整板正则 Hall 仍成立。一般情形尚未证明，也没有得到正则 Hall 的有限反例。无条件界仍为 $3n^2+n-34\le5P_n\le3n^2+2n$（$n\ge20$）。

## V10：从中心匹配到同时预留桥点

以 V5 修复布局 $W_n$ 为参考，令 $E=f\setminus W_n$、$H=W_n\setminus f$，分别称为新增点和缺失点。零起点坐标下，

$$
\ell(z)=\min(z,n-1-z),\qquad\delta(x,y)=\ell(x)-\ell(y),\qquad d=|\delta|.
$$

若两个坐标 $z$ 均满足 $\ell(z)\ge12$、$2\ell(z)+54\le n$，则称该点正则。把正则新增点称作**请求**，将它与横纵坐标差均不超过 2 的缺失点相连。正则 Hall 要求每张合法方板的全部请求都能同时匹配。最少未匹配数记作 $D_*$。

| 结论 | 已证明的范围 | Lean |
|---|---|---|
| 中心独立匹配 | 所有 $-3\le\delta\le3$ 的请求同时匹配到 $-4\le\delta\le5$，不限制其他区域 | [HearthHall](GuardStrips/HearthHall.lean) |
| 交界区预留 | 所有 $4\le\delta\le8$ 的请求同时匹配到 $2\le\delta\le10$，避开两种特殊相位的全部孔位 | [TwinPaid](GuardStrips/TwinPaid.lean) |
| 右翼紧集 | $\delta\ge9$ 的请求集若刚好用尽邻点，每个邻点都具有强制双点开关结构 | [BankTight](GuardStrips/BankTight.lean) |
| 多桥点抵扣 | 右翼每个连通分量可额外预留一个普通桥点 | [BankComponents](GuardStrips/BankComponents.lean) · [TwinRelease](GuardStrips/TwinRelease.lean) |

这里的**桥点**是同时邻接正向交界区请求（偏移 4 至 8）和右翼请求（偏移至少 9）、自身偏移为 5 至 10 的缺失点。将两坐标深度的较小者加上象限修正（偶数阶右上或左下加 5，否则加 0），模 10 得相位 $\tau$。$(\delta,\tau)=(9,7),(10,2)$ 为特殊类型，其余为普通类型。

具体地，任取请求子集 $Q$，在其中的右翼请求与全部缺失点之间按距离连边。记 $J(Q)$ 为 $Q$ 产生的普通桥点，$c(Q)$ 为含这些桥点的右翼连通分量数，$K(Q)$ 为 $Q$ 中偏移 $-2$ 至 $3$ 的请求。则

$$
|Q|-|N(Q)|\le |K(Q)|+|J(Q)|-c(Q).
$$

因此，若违例集中没有中心六线请求，它必须含两个由**同一右翼分量**连接的普通桥点。这里是普通图连通性，不要求这条连接路径在某个匹配下交替。计数用的六线核心与独立匹配覆盖的七线区域不是同一个集合。

**两个 128 阶例子说明为什么必须允许交界区改道。** 在 $q=(26,17)$ 或 $(32,22)$ 处，右翼两个请求的邻集恰为 $q$ 和 $q+(0,-2)$，故右翼不能让出 $q$。交界区请求改用 $q+(-1,3)$ 即可。这否定了“每个桥点都能单靠右翼腾出”的加强命题；两张板本身均满足 Hall。[构造与 Lean 验证](GuardStrips/BankExample.lean)

## V10：交替路径如何精确计算剩余亏损？

只保留真正可能导致交换失败的**活跃边**：对请求 $p$、缺失点 $q$，需要某个在 $f\cup W_n$ 中被占据且超额的中心，其闭王步窗口同时含 $p,q$。若该中心是新增点，则它必须是 $p$；若是缺失点，则必须是 $q$。只删去活跃邻点的移植仍然合法，因此在所有合法板上，活跃图的普遍 Hall 条件与原猜想等价。**不主张单张板的两种亏损永远相等。** [交换引理](GuardStrips/RigidCutActive.lean) · [等价证明](GuardStrips/RigidCutLift.lean)

把请求分成 $A=[-3,3]$、$B=[4,8]$、$C$ 为其余偏移。三组各自可匹配。先在每个重复使用的孔位保留一个使用者，再从未匹配请求沿冲突边走向孔位、沿匹配边反向走向当前使用者。能到空孔时进行增广；若不能，可达请求恰好构成已匹配集合加该根所含的唯一极小违例集。[路径证明](GuardStrips/ReliefCircuit.lean) · [终止与精确亏损](GuardStrips/ReliefTerminal.lean) · [方板重排](GuardStrips/ReliefRepair.lean)

对任意选定的边关系 $R$，封锁同一批缺失点 $S$，让三组分别在剩余孔位上重新做最大匹配，未匹配数为 $d_i(S)$。有精确公式

$$
D_R=\max_{S\subseteq H}\bigl(d_A(S)+d_B(S)+d_C(S)-|S|\bigr).
$$

- 若解除 $y\in S$ 的封锁能使某组亏损下降 1，则称该组需要 $y$。一次交替搜索可找出该组需要的全部孔位。
- 从 $U_0=H$ 开始，每轮仅保留至少两组需要的孔位。第一轮留下共享孔位；此后删去的孔位均可从上式的搜索范围排除。最多 $|H|$ 次缩减即稳定。
- 若存在正则 Hall 反例，则可取一张修改总数最小的西北角增益板。在它的活跃图上，全部共享孔位从第一轮起永久保留，合计需求恰比孔位数多 1，任何真子集都不超额。**反过来，仅仅剩下非空稳定集不能判定违例。**

[精确公式](GuardStrips/DrainThree.lean) · [可消除性](GuardStrips/DrainKernel.lean) · [交替搜索判据](GuardStrips/DrainPath.lean) · [极小集刚性](GuardStrips/DrainCircuit.lean) · [正则反例的等价条件](GuardStrips/DrainObstruction.lean)

## V10：有限排除与线性系数

**任意至多四个正则请求都可以同时匹配，甚至只用活跃边。** 因此任何正则违例至少需要 5 个新增点和 4 个缺失点。进一步，V9 的 33 种例外相位中，只有半径 6 内存在至少四个真实缺失点、且近处两个缺失点合计受到至少两个其他请求活跃争用的点才需要计费。其余请求可以同时匹配。[小集定理](GuardStrips/RigidCutSmall.lean) · [局部计费](GuardStrips/RigidCutPrice.lean)

令 $A_{\rm out}$ 为 $d>17$ 的全部新增点数。以局部计费、普通桥点抵扣以及两种图上第 $j$ 轮的三组亏损中最小两项之和共同取最小值，得到新上界 $\lambda_j$（精确定义见论文第 12 页）。已证

$$
D_*\le\lambda_j\le\Lambda_{\rm IX},\qquad
[P(f)-P(W_n)-\lambda_j-10920]_+^2\le9984A_{\rm out}.
$$

对固定 $j$ 和任意非负整数预算 $a_n=o(n^2),b_n=o(n)$，在 $A_{\rm out}\le a_n,\lambda_j\le b_n$ 的布局中取最大值，线性系数为 $1/5$。尚未证明一般最优值可在损失 $o(n)$ 人的前提下满足这两项预算。[渐近定理](GuardStrips/DrainRate.lean)

## V10：复现

~~~bash
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/hearth.py check-core.lean
cmp GuardStrips/HearthData.lean check-core.lean
python scripts/twin.py check-belt.lean
cmp GuardStrips/TwinData.lean check-belt.lean
python scripts/rigid_cut.py
python scripts/drain.py 240 --family edge
python scripts/drain.py 240 --family ribbons
~~~

也可传入 `python scripts/drain.py 128 --file board.txt --witness`（128 行 01 或点井号）。程序会核对合法性、独立匹配、预留、增广和亏损。在 240 阶 `ribbons` 样例中，活跃图的 130 个初始未匹配请求全部通过增广解决；共享集从 876 缩至 220 再到 140，非空但无亏损。限制付款偏移后，共享集从 560 缩至 0。这些是样例复算，不是一般最优板的结论。

V10 审计 536 条声明，309 条的依赖链包含 `native_decide`，未发现 `sorryAx`。两个新势函数、局部排除、圆柱有限块性质和两张 128 阶实例都包含 Lean 有限验证。下列旧版记录保留当时的范围与审计数字。

---

## V9 存档：对角线交界区的正则 Hall 定理

**Prisoners and Guards · V9 — Matching across the diagonal interface**

[第九篇论文（10 页 PDF）](paper/interface.pdf) · [LaTeX](paper/interface.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [匹配复算](scripts/bridge.py) · [搜索记录](data/patch-search.json)

在普通 $n\times n$ 棋盘上，每个囚犯的板内王步邻格中，囚犯不能超过一半。以 $P(f)$ 表示合法布局的人数，$P_n$ 表示最大值。目标是证明

$$
P_n=\frac35 n^2+\frac15 n+o(n).
$$

**本次证明了交界区本身的匹配，不是整个正则 Hall 条件。** 对每张合法方板，绝对偏移 **4 至 8** 的全部正则新增点，可以同时匹配到绝对偏移 **2 至 10** 的不同真实缺失点。两条对角线、两侧、所有相位一起匹配，不要求其余地方与参考板相同。还没有找到有限反例。对一般方板，已证无条件界仍是 $3n^2+n-34\le5P_n\le3n^2+2n$（$n\ge20$）。

## V9：什么已经匹配，什么还可能冲突？

参考布局 $W_n$ 取 V5 的修复构造，满足 $0\le3n^2+n-5P(W_n)\le34$。比较 $f$ 与 $W_n$：新增点 $E=f\setminus W_n$，缺失点 $H=W_n\setminus f$。两点横、纵坐标差都不超过 2 就连边。用从 0 开始的坐标，定义

$$
\ell(z)=\min(z,n-1-z),\qquad \delta=\ell(x)-\ell(y),\qquad d=|\delta|.
$$

若两个坐标 $z$ 都满足 $\ell(z)\ge12$ 且 $2\ell(z)+54\le n$，称该点为正则点。只取正则新增点 $E_*$ 作为左侧，右侧仍取全部 $H$。对 $Q\subseteq E_*$ 记邻集为 $N(Q)$，最少无法匹配的点数为

$$
D_*=\max_{Q\subseteq E_*}\bigl(|Q|-|N(Q)|\bigr).
$$

正则 Hall 条件要求对每张合法板都有 $D_*=0$。以下结论均不假设它成立。

1. **交界区。** 把任意一批 $4\le d\le8$ 的正则新增点装入参考板，只删除它们的缺失邻点。将两侧分别读成九位宽的行，中间五位可改，外侧四位只可删。对相邻两行赋一个取值为 0 或 1 的势；每十行的净人数上限分别为 53 和 54，加上端点势差。整段求和后势差消失。这对每个子集成立，所以存在上述同时匹配。[Lean 结论](GuardStrips/BridgePrice.lean) · [棋盘到行约束](GuardStrips/LedgeLink.lean) · [有限检验](GuardStrips/LedgeCheck.lean)
2. **两翼。** 另一个匹配把 $\delta\le-3$、$\delta\ge8$ 的正则新增点及若干额外相位同时覆盖。按带符号偏移和十进制周期相位分类，在 $-3\le\delta\le8$ 的 49 种参考空位中覆盖 16 种。记其余 33 种中的实际正则新增点为 $X$。这是这套匹配方法的例外表，不是反例表。[Lean](GuardStrips/WingResidual.lean) · [相位复算](scripts/wing.py)
3. **两套匹配不能直接相加。** 划分为中心 $K$（$-2\le\delta\le3$）、正向交界区（$4\le\delta\le8$）和两翼剩余部分。唯一可能重复计入的缺失点是桥点 $J$：其 $5\le\delta\le10$，且同时邻接正向交界区与 $9\le\delta\le14$ 的正则新增点。于是有下述局部上界，只需读取 $d\le14$ 的差异。[重叠证明](GuardStrips/Bridge.lean) · [亏损上界](GuardStrips/BridgePrice.lean)

$$
D_*\le\Lambda:=\min\bigl(|X|,\ |K|+|J|\bigr).
$$

特别地，若没有中心新增点也没有桥点，整张板满足正则 Hall。例如，全部正则新增点可任意分布在 $\delta\le-3$、$4\le\delta\le8$、$\delta\ge15$ 这三段，数量不受限。反过来，$\Lambda>0$ 不代表匹配失败。

## V9：反例的必要结构与线性系数

**有限反例的等价形式。** 只需检查西北角的一个沿 $(10,10)$ 平移不变的模板是否存在有限增益修改。也可只检查边长为 20 的倍数、修改全部在正则西北角的方板。若正则 Hall 失败，一定能在其中找到一个极小违例集 $Q$：

- $|Q|=|N(Q)|+1$，删去任一点后邻集不变，所有真子集满足 Hall；
- 每个邻点至少连到两个请求，任意非平凡二分的两边都共享邻点；
- $Q$ 命中例外相位，$Q\cup N(Q)$ 命中 $5\le d\le8$，并且 $Q$ 有中心点或产生桥点；
- 在参考板上只添加 $Q$、删除 $N(Q)$，恰好多出一人且仍合法。由 V8 的复制定理，这足以否定目标系数。

[模板等价](GuardStrips/CornerNormalInfinite.lean) · [极小集](GuardStrips/HallCircuit.lean) · [反例提取](GuardStrips/BridgeCore.lean) · [等价定理](GuardStrips/BridgePrice.lean)

**无条件面积界。** 令 $A$ 为全部新增点中 $d>17$ 的数量。对间隔为 8 的各层同时求和，得到

$$
\bigl[P(f)-P(W_n)-D_*-10920\bigr]_+^2\le9984A,\qquad [t]_+=\max(t,0).
$$

这里可以把 $D_*$ 换成 $\Lambda$。因此，对任意非负整数预算 $a_n=o(n^2)$、$b_n=o(n)$，在 $A\le a_n$、$\Lambda\le b_n$ 的布局中取最大值，**线性系数恰为 $1/5$**。对一般最优值，如果能找到只损失 $o(n)$ 人且 $A=o(n^2)$ 的近优序列，则目标公式等价于这条序列上的 $D_*=o(n)$。尚未证明这样的序列总存在；即使解决正则 Hall，也仍需处理面积问题。[分层求和](GuardStrips/BridgeArea.lean) · [渐近结论](GuardStrips/BridgeRate.lean)

## V9：验证与反例搜索

使用仓库指定的 Lean、Python 3.10+ 和 C++17。以下为 Git Bash 命令，最后一行是较大的可选搜索。

~~~bash
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/wing.py
python scripts/bridge.py 240 --family edge
python scripts/bridge.py 240 --family ribbons
python scripts/ledge.py check.lean
cmp GuardStrips/LedgeData.lean check.lean
c++ -O3 -std=c++17 scripts/patch_transfer.cpp -o patch_transfer.exe
python scripts/patch_search.py --engine ./patch_transfer.exe --verify
python scripts/patch_search.py --engine ./patch_transfer.exe --strip -4 9
~~~

- 传入自有棋盘：`python scripts/bridge.py 128 --file board.txt --witness`，文件为 128 行等长的 01 或点井号。程序核对合法性，输出匹配、桥点与亏损；有亏损时还会提取极小违例。边长 240 的 `edge` 示例有 14 个桥点，8 个交界区请求全部匹配；`ribbons` 示例的 $\Lambda=422$，实际 $D_*=0$。
- [数值记录](data/patch-search.json)：固定带外模板，对五条指定带做两行状态递推，均以零增益闭合，最宽为 $-4\le x-y\le9$。另有 30 个有限窗口搜索，其中 12 个报告不可行，18 个超时未决。**未决不作排除，有限带宽不外推。**
- Lean 审计 350 条声明，其中 200 条的依赖链含 `native_decide`，未发现 `sorryAx`。交界区的两个有限势检验已纳入 Lean；独立搜索只形式化了[递推与闭合判据](GuardStrips/PatchScore.lean)，未把 C++ 的五个大型数值实例当作 Lean 证明。此前各版的审计数字只对应当时版本。

---

## V8 存档：最优方板的匹配结构与 Hall 亏损

**Prisoners and Guards · V8 — Hall deficits on square king graphs**

[第八篇论文（12 页 PDF）](paper/hall.pdf) · [LaTeX](paper/hall.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [匹配复算](scripts/hall.py) · [补丁检验](scripts/regular_patch.py)

普通 $n\times n$ 棋盘上，每个囚犯的板内王步邻格中，囚犯不能超过一半。合法布局 $f$ 的人数记为 $P(f)$，最大值为 $P_n$。我们研究

$$
P_n\stackrel{?}{=}\frac35 n^2+\frac15 n+o(n).
$$

**一般情形仍未证明。** 目前的无条件界是 $3n^2+n-34\le5P_n\le3n^2+2n$（$n\ge20$）。V8 证明了每个全局最优布局的净增益都能用靠近对角线的未匹配点表示，并把猜想等价地拆成两个条件。其中一个条件只要找到一张有限反例，就能否定猜想。

## 最优布局的增益在哪里？

取 V5 的修复构造 $W_n$ 作为参考，$0\le3n^2+n-5P(W_n)\le34$。以左上角为 $(0,0)$，令

$$
d(x,y)=\min\{|x-y|,\ |x+y-(n-1)|\}.
$$

把新增点 $E=f\setminus W_n$ 和缺失点 $H=W_n\setminus f$ 分列两边，横、纵坐标差都不超过 2 就连边。因为一个王步窗口的直径为 2，把一批缺失点装回去，同时删去与之冲突的新增点，仍是合法布局。

- **对任何合法布局**，$d\ge18$ 的新增点都能匹配到互不相同的真实缺失点。这由四个圆柱上的匹配投影得到，靠近末行清空处的人为空缺不会参与。
- **对每个全局最优布局**，有同一组匹配同时覆盖全部缺失点和全部 $d\ge18$ 的新增点。余下新增点全部在 $d\le17$，恰有 $P_n-P(W_n)$ 个。**限制位置不等于限制数量**：这条带仍能容纳线性多个点。
- **对最接近参考板的最优布局**，任意非空缺失点集的邻集都严格更大。因而可以指定一个带内新增点不被匹配。固定任意外部匹配后，每处差异都有一条沿匹配边和冲突边交替走向带内新增点的有限路径，但尚无拥塞界。

证明：[方板交换](GuardStrips/SquareHall.lean) · [匹配合并](GuardStrips/HallPorts.lean) · [外部投影与最优匹配](GuardStrips/BulkMatching.lean)

## 主定理：猜想等价于哪两个条件？

对每个坐标 $z$ 写 $\ell(z)=\min(z,n-1-z)$。若横纵两个坐标都满足 $12\le\ell(z)$ 且 $2\ell(z)+54\le n$，称该点为**正则点**。对所有边长 $n\ge20$，以下两条**合起来**等价于目标公式：

1. **正则 Hall 条件**：对每张合法板，每个由正则新增点组成的集合 $Q$ 都有 $|N_H(Q)|\ge|Q|$。缺失点不必是正则点，检验时不必知道 $P_n$。
2. **面积逼近**：存在一列合法板 $f_n$，使 $P_n-P(f_n)=o(n)$ 且 $|f_n\triangle W_n|=o(n^2)$。只要求存在这样的一列，不要求所有最优板都接近参考板。

两条在一般情形下都还没有证明。关键是下面几条可以独立使用的定理。

**有限反例放大。** 若第 1 条在某张 $m$ 阶板上失败，令 $a=|Q|-|N_H(Q)|>0$。在参考板上插入 $Q$ 并删去其邻集，就得到可移植的局部改动。对任意 $j\ge1$ 及与 $m$ 同奇偶的 $N\ge m+20mj$，在 $W_N$ 的四个角区分别沿对角线平移改动，能得到只改 $d\le m$ 的合法板，人数**恰为** $P(W_N)+ja$。因此沿一列边长，线性系数的上极限至少为 $1/5+a/(20m)$。这里的「有限」不意味着只需搜索到某个已知阶数。

**无条件的局部抵扣。** 所有自身不在 $5\le d\le8$、且没有该区间内缺失邻点的正则新增点，可以同时匹配。因此任何可移植的正收益改动都必须触碰这个交界区。否则重复 157 次会与 V6 的固定交界上界矛盾。

**压缩与宽度升级。** 记 $B_n(w)$ 为只准在 $d\le w$ 改动参考板时的最优人数。任意合法板若有 $A$ 个新增点，令 $b=\lfloor\sqrt A\rfloor$，则

$$
P(f)\le B_n(21+8b)+b.
$$

第 2 条因而等价于存在一列只改 $o(n)$ 宽带且损失 $o(n)$ 的布局。另一方面，第 1 条等价于每个**固定**宽度的 $B_n(w)$ 都有目标展开式，也等价于每个**次线性**宽度都有该展开式。若第 1 条成立，还有定量估计 $B_n(w)\le P(W_n)+624w+312$ 及

$$
[P(f)-P(W_n)-13416]_+^2\le19968\,A,\qquad [x]_+=\max(x,0).
$$

证明：[等价定理](GuardStrips/RegularHall.lean) · [放大与面积界](GuardStrips/Amplification.lean) · [交界障碍](GuardStrips/RimObstruction.lean) · [压缩](GuardStrips/BulkCut.lean) · [次线性极限](GuardStrips/BulkLimit.lean)

## 圆柱：一组匹配同时给出所有半径的最佳抵扣

这里的二分图比较**模板与移植圆柱**，不是上面的方板图。沿用下文 V7 的 $C,H_+,H_-,X$。取模板有而移植后没有的空缺中 $d\le r$ 的部分 $U_r$，反向差异为 $V$，同一圆柱内按距离 2 连边。定义

$$
D_r=\max_{Q\subseteq U_r}(|Q|-|N_V(Q)|),\qquad R_r=[H_++2X-H_--2D_r]_+.
$$

一组覆盖 $V$ 的匹配能对**每个** $r$ 同时在 $U_r$ 留下恰好 $D_r$ 个空缺。计算 $D_r$ 只需读到 $r+4$。有 $D_r\le C$，且对 $r\ge8$ 不弱于 V7 的局部抵扣。对任意半径序列和相位表，若布局损失为 $o(n)$，则 $R_r=o(n)$ 等价于目标公式成立且 $C-D_r=o(n)$。

- **受限最优值**：只优化存在某个相位表使 $R_r\le b(n)$ 的布局，则对任意非负 $b(n)=o(n)$ 和任意半径序列，最优线性系数都是 $1/5$。
- **严格分界**：在 V7 的直边开关族中，存在相位使 $R_{r(n)}=o(n)$ 当且仅当最终总有 $r(n)\ge9$。例如 $n=440$、规范相位，$P=116243$、$C=45$，$(D_8,R_8)=(16,4)$ 而 $(D_9,R_9)=(41,0)$。这不是一般最优板的半径定理。
- **一种证明方法的障碍**：在平移不变、用水平与垂直重叠势作差的密度证书中，$4\times5$ 和 $5\times5$ 窗口不可能在每个合法片段上非负、同时在参考板正则角区逐窗取等。后者即使允许总和为正的任意整数格权也不行。证书用 73 个正窗口和 37 个来自真实 128 阶参考板的负窗口；这不排除更大的窗口或位置相关的势。

证明：[同时最优](GuardStrips/CylinderHallPriority.lean) · [局部判据](GuardStrips/RadiusDebt.lean) · [8/9 分界](GuardStrips/RadiusThreshold.lean) · [带权障碍](GuardStrips/CornerWeights.lean)

## 复现 V8

~~~bash
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/count_six.py
python scripts/hall.py 440 --family edge --radius 8
python scripts/hall.py 440 --family edge --radius 9
python scripts/hall.py 80 --profile --witness
python scripts/regular_patch.py 120 --family seam --copies 1
python scripts/corner_dual.py
~~~

两个匹配脚本都支持 `--file board.txt`（每行一个棋盘行，`1` 或 `#` 表示囚犯，`0` 或 `.` 表示守卫）。`regular_patch.py` 的 `regularDefect` 若为正，就能用 `--witness` 导出违反 Hall 的集合。`--copies k` 会实际创建边长为 $n(1+20k)$ 的棋盘，内存按面积增长。示例中的移植不增员，只检验构造与计数。

V8 审计共 274 条声明，其中 162 条的依赖链包含 `native_decide`，未发现 `sorryAx`。这包括早期版本的大型有限表验证。新加入的局部势障碍数据由内核核验。Python 复算不能替代 Lean 对所有边长的证明。

---

## V7 存档：圆柱亏损与方板的线性项

**Prisoners and Guards · V7 — Signed compensation on square king graphs**

[第七篇论文（9 页 PDF）](paper/compensation.pdf) · [LaTeX](paper/compensation.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [独立复算](scripts/compensation.py)

普通 $n\times n$ 棋盘上，每个囚犯的板内王步邻格中，囚犯不能超过一半。记合法布局人数为 $P$，最大值为 $P_n$。我们想证明

$$
P_n=\frac35 n^2+\frac15 n+o(n).
$$

**一般情形仍未证明。** 对 $n\ge20$，本项目证明的无条件人数界仍是 $3n^2+n-34\le 5P_n\le3n^2+2n$。这一版找出了旧判据多收的一笔代价，证明了一个只检查对角线附近的抵扣定理，并把一项局部估计的最优常数确定为 7。

## V7：为什么要先抵消再取正部？

写 $n=10k+s$，$20\le s\le29$，每五层为一块。四个角各读一条九格宽的对角带。每块以 $z=\Phi_{\rm 入}+2m-53-\Phi_{\rm 出}$ 计费，其中 $m$ 是五层带内人数，$\Phi$ 是旧的两行势函数。记 $H_+=\sum[z]_+$、$H_-=\sum[-z]_+$，$[a]_+=\max(a,0)$。正项是超额，负项是可以抵扣的余量。

四侧直边按「满、空、满、同相交替、同相交替」选模板，每侧每块可独立选相位。每个直边区间首尾各四格（距角平分线偏移 5 至 8）中，记模板有而实际没有的总数为 $M$，反之为 $X$。按 V6 方法把四侧分别移植进圆柱，$C$ 是四个圆柱距其精确容量的总亏损。V6 用 $J=[H_++2X-2C]_+$；V7 改用

$$
\boxed{R=[H_++2X-H_--2C]_+.}
$$

- **精确判据。** 任取一列合法布局，若 $P_n-P=o(n)$，则一般方板的目标公式成立**当且仅当** $R=o(n)$，任意相位表都可以。对 $5P\ge3n^2+n-34$ 的布局序列，旧条件 $J=o(n)$ 等价于该布局达到目标展开式且 $H_-=o(n)$。后一个要求确实可能多余。
- **相位的局限。** 若直边实际人数和模板人数为 $A,T$，最后短行清空的人数为 $L$，则 $A+C=T+X+L$。因而换相位只能通过 $L$ 改变 $X-C$，变化最多 16，且每个 $n\ge30$ 都能取到。只比较每侧固定相位的 16 种计划即可最小化 $R$。这不适用于下述局部替代量。
- **反例。** 在修复构造的西北角，依次以 $(11+10a,16+10a)$ 为中心，把左右两个囚犯移至上下两格，$0\le a<m=\lfloor(n-40)/20\rfloor$（$n\ge40$）。每次操作产生相邻两块的 $+3,-3$，人数不变。对任意相位都有 $R=0$，但 $J\ge3m-136$；旧测试即使选最佳相位也不必要。这里证明的是布局达到 $1/5$ 的速率，不是每一张都全局最优。

## 怎样只看局部就给圆柱亏损下界？

在圆柱上选一批「模板有、移植后没有」的位置 $U$。把与所选位置横、纵距离都不超过 2 的所有反向差异放入 $V$（可以多选反向差异）。补回 $U$，删去 $V$，每个受影响的王步窗口都由模板或原圆柱中的合法窗口逐格控制。因此

$$
C=\max_{U,V:\ N(U)\subseteq V} (|U|-|V|).
$$

任意一组这样的集合都给出下界。取全部差异可得等号，但那又要读全部直边。**真正的局部证书**只选端部四格内的空缺。冲突只能延伸到偏移 12。记偏移 9 至 12 中移植后比模板多的占用为 $Y$（两端重叠只算一次，不计已清空的末行），则

$$
C\ge[M-Y]_+,\qquad R\le R_{\rm loc}:=[H_++2X-H_--2[M-Y]_+]_+ .
$$

已知输入合法时，这个检查只需 $O(n)$ 格。若 $Q_n(r)$ 是存在相位表使 $R_{\rm loc}\le r$ 的最大人数，则

$$
3n^2+n-34\le 5Q_n(r)\le 3n^2+n+538+\tfrac52 r.
$$

故任意 $r(n)=o(n)$ 都给出**这类棋盘的最优线性系数 $1/5$**，上述西北角开关族甚至满足零预算。**剩下的缺口**是为至少一列距 $P_n$ 仅 $o(n)$ 的布局构造足够的抵扣。精确判据本身不提供这样的布局。

## 另一条路线：失败块的最优摊销代价

记 $S$ 为四条角带内人数，$B$ 为没有任何一对侧翼相位能通过局部合法性测试的块数。V6 中单块超额的精确上限是 13。V7 给通过和失败两种转移使用同一个新势函数，证明

$$
2S\le212k+7B+24,\qquad H_+-H_-\le7B+44.
$$

**7 对这两条估计都最优**：即使允许任意固定加项、只看 $P\ge P_n-26n$ 的棋盘，也不能换成更小的有理数。这不等于说单块上限变成 7，更不意味着已经解决损失为 $o(n)$ 的情形。代回方板后得到对每张合法棋盘和每个相位表都成立的改进：

| 版本 | $5P+5C$ 的上界 |
|---|---|
| V6 | $3n^2+n+748+65M+5X$ |
| V7 | $3n^2+n+618+35M+5X$ |

## 证明与复现

| 结果 | Lean 文件 |
|---|---|
| 精确恒等式、16 种常相位、常数 16 的锐性 | [计数](GuardStrips/CreditIdentity.lean) · [选择](GuardStrips/CreditPlan.lean) · [锐性](GuardStrips/CreditSharp.lean) |
| 有符号判据、近最优序列充要条件 | [Signed](GuardStrips/Signed.lean) |
| 冲突覆盖、局部证书、受限最优值 | [合法性](GuardStrips/Exchange.lean) · [最大差](GuardStrips/ExchangeCut.lean) · [系数](GuardStrips/ExchangeCollar.lean) |
| 混合转移、常数 7、改进人数界 | [上界](GuardStrips/FluxTheorem.lean) · [高密度锐性](GuardStrips/FluxDense.lean) · [方板](GuardStrips/FluxRim.lean) |
| 两个开关族、末块无例外与严格分离 | [端部](GuardStrips/EdgeSwitchFamily.lean) · [正负步](GuardStrips/SeamSwitchFlux.lean) · [零净值](GuardStrips/ZeroNet.lean) · [分离](GuardStrips/SeamSwitchFamily.lean) |

~~~bash
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/count_six.py
python scripts/compensation.py 440
python scripts/compensation.py 440 --flip 15
python scripts/compensation.py 240 --family ribbons --radius 12
python scripts/flux_potential.py "${TMPDIR:-/tmp}/FluxData.lean"
cmp GuardStrips/FluxData.lean "${TMPDIR:-/tmp}/FluxData.lean"
~~~

使用仓库指定的 Lean 工具链和 Python 3.10+。最后两行在 Git Bash 中可将临时路径换为任意可写位置。也可用 `--file board.txt` 传入 $n$ 行等长的点井号或 01 棋盘。示例 $n=440$ 的接缝开关族人数为 116243，$H_+=60,H_-=66$。默认相位 $C=44,J=12,R=R_{\rm loc}=0$；翻转四侧后 $C=1372,J=44,R=0,R_{\rm loc}=2642$。程序会核验整个输入的合法性和移植后的人数，并不搜索全局最优。

V7 当时的审计列出 194 条声明，120 条的依赖链含 `native_decide`，其余不使用此机制；未发现 `sorryAx`。常数 7 的上界依赖编译求值，稠密反例的锐性证明只依赖三个标准公理。Python 可独立重建势表，不能替代 Lean 的无限族证明。

---

## 第六版归档：只检查直边端部的方板边界项定理

**Prisoners and Guards · v6 — Local control of the boundary term on square kings graphs**

[第六篇论文 PDF](paper/end-control.pdf) · [LaTeX](paper/end-control.tex) · [主定理](GuardStrips/RimLaw.lean) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [复算程序](scripts/wedge.py)

在普通 $n\times n$ 方板上，每个囚犯的板内王步邻格中，囚犯不超过一半。记最大人数为 $P_n$，令 $c_n=(P_n-3n^2/5)/n$。

**一般问题尚未解决。** 已知 $3n^2+n-34\le5P_n\le3n^2+2n$（$n\ge20$），所以 $1/5\le\liminf c_n\le\limsup c_n\le2/5$。V6 把获得最优系数 $1/5$ 的一个充分条件从比较约 $n^2$ 格，削弱到只比较不超过 $16n$ 格。下面的开关族说明这种削弱有实质区别。

## V6 主定理

令 $n=10k+s$，$20\le s\le29$，从外向内看前 $5k$ 层。在深度 $t$ 的一侧，去掉两端各 5 格的角区，余下直边区间的绝对坐标为 $t+5,\ldots,n-6-t$。每侧每五层按「满、空、满、交替、交替」选模板，同组两个交替层在同一列或行同相，各侧各组可独立选相位。

- $D$：四侧全部直边区间与模板的不同格数。
- $E=M+X$：**只看每个区间首尾各 4 格**，即距角平分线偏移为 5 至 8 的位置。$M$ 是比模板少的占用，$X$ 是多的占用。总计仅检查 $160k=16(n-s)$ 格。无需限制中间格、九位角带或中心方块的排法，但棋盘必须合法。

对任一合法布局、任一相位表，其人数 $P$ 满足

$$
\boxed{5P\le 3n^2+n+748+65M+5X\le 3n^2+n+748+65E.}
$$

若 $R_n(r)$ 是允许存在某个相位表使 $E\le r$ 时的最大人数，则

$$
3n^2+n-34\le 5R_n(r)\le 3n^2+n+748+65r.
$$

因此任意非负整数预算 $r(n)=o(n)$ 都给出最优线性系数 **$1/5$**。逆向看，若要比 $3n^2/5+n/5$ 多 $\epsilon n$ 人，任何模板都必须有 $65M+5X\ge 5\epsilon n-748$。

**通向一般方板的缺口。** 只要存在距全局最优值差 $o(n)$ 人、且 $E=o(n)$ 的合法布局序列就够了，甚至不必每张都最优。这个蕴含已在 `Arms.fifth_from_rim` 中证明，但没有证明这样的序列存在。

### 为什么可以不管中间的格子？

把每一侧的实际梯形直边区移植进高 $5k+3$、周长 $2n$ 的最优圆柱模板。端部四格保留实际与模板的交集，靠中心的最后一个短区间清空。每个待检邻域都可用原棋盘或圆柱模板的合法性控制。圆柱容量给出移植部分的人数上界，不需要估计中间有多少格改变。

| 关键环节 | Lean 证明 |
|---|---|
| V5 原来留在论文的实板分解、直边计数、失败计费、修复后全局匹配、极限 | [分解](GuardStrips/ArmShell.lean) · [计数](GuardStrips/ArmMeasure.lean) · [计费](GuardStrips/ArmFault.lean) · [匹配](GuardStrips/ArmWitness.lean) · [极限](GuardStrips/ArmLimit.lean) |
| 四侧移植的合法性、精确人口比较和核心密度 | [局部](GuardStrips/WedgeLaw.lean) · [计数](GuardStrips/WedgeCount.lean) · [核心](GuardStrips/ArmCore.lean) |
| 合法角块的最大单步超额由粗估 42 降为精确的 13，给出取等的 40 阶实板 | [上界](GuardStrips/BandFreeBound.lean) · [取等](GuardStrips/BandSharp.lean) |
| 端部定理、圆柱亏损抵扣及更弱的充分条件 | [主定理](GuardStrips/RimLaw.lean) · [抵扣](GuardStrips/WedgeBalance.lean) · [局部余量](GuardStrips/WedgeResidual.lean) |
| 任意全局最优板的稀疏缺陷 | [周期扩张](GuardStrips/SquareResidual.lean) |
| 棋盘染色终局与最优值的差距及比值趋于 $5/6$ | [极限](GuardStrips/TerminalLimit.lean) |

### 反例：达到目标线性增益，不代表直边整体接近模板

令 $m=\lfloor(n-60)/20\rfloor$（$n\ge60$）。在修复构造的上侧选 $m^2$ 个不相互干扰的位置，各自独立选择是否交换：

~~~text
111       101
000  ->   101
111       101
~~~

[开关族定理](GuardStrips/SwitchFamily.lean)给出 $2^{m^2}$ 张不同的合法布局，全部 $E=0$、人数相同，距 $E=0$ 类最大值至多差 156 人。全部开关打开时，对任意相位表都有 $D\ge4m^2\ge n^2/400$（$n\ge160$）。这反驳了“达到该线性增益就必有 $D=o(n)$”，**并未反驳**“存在另一张全局最优板满足 $D=o(n)$”。

以 $n=160$ 为例：33,554,432 张不同布局，每张 15,387 人。全开时最小 $D=100$，而 $E=0$。这是构造人数，不是一般最优值。

### 全局结果及尚未完成的步骤

每张最优板都能原样嵌入周期为 $(n+2)\times(n+2)$ 的合法扩张。用已有的局部密度证书，正余量的 $4\times5$ 窗口数不超过 $208(n+36)$。因此它们占总面积的比例趋零，但仍可能沿对角线集中，不能据此断定 $E=o(n)$。

另一条已形式化的充分条件是令 $H_+$ 为九位角带各块正超额之和，$C$ 为四个移植圆柱距其容量的总差，$J=\max(0,H_++2X-2C)$。若某个与全局最优相差 $o(n)$ 人的序列满足 $J=o(n)$，也能推出 $c_n\to1/5$。具体局部公式和未解决处见论文第 7 页。

## 复现 V6

在项目根目录使用锁定的 Lean 工具链和 Python 3.10+。冷构建需要运行较大的有限检查。公理审计区分标准公理与 `native_decide` 的编译求值；`Band.Free.checked` 和取等实例使用后者。未重新证明外部的 Mütze 中间层定理，六行重构图中的应用仍是带明确前提的归约。

~~~bash
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/count_six.py
python -B research-notes/check.py
python scripts/free_band.py
python scripts/wedge.py 160
python scripts/wedge.py 160 --word 0
~~~

可用 `--word 0x123` 指定开关、`--draw` 打印布局，或用 `python scripts/wedge.py 100 --file board.txt` 验证自己的布局（100 行，每行 100 个 `.#` 或 `01` 字符）。程序分别最小化 $D$ 和 $E$；报告的 $M,X,C$ 对应选定的最小 $E$ 模板。

---

## 第五版归档：密度等号、结构刚性与方板的边界项

> 下文保留 V5 发布时的结论和证明范围。提到“尚未形式化”的方板几何计数、全局匹配和极限步骤已由 V6 补上。

**Prisoners and Guards · v5 — Density rigidity and the boundary term for square kings graphs**

[第五篇论文 PDF](paper/rigidity.pdf) · [LaTeX](paper/rigidity.tex) · [Lean 入口](GuardStrips.lean) · [公理审计](scripts/Audit.lean) · [上次研究笔记](research-notes/README.md)

普通矩形棋盘中，每个囚犯的横、竖、斜**板内**邻格里，囚犯不得超过一半。记最大人数为 $P(h,w)$，方板记为 $P_n=P(n,n)$。角、边、内部的占用邻居上限分别是 1、2、4。

## 方板：无条件上下界

$$
\boxed{3n^2+n-34\le 5P_n\le3n^2+2n\qquad(n\ge20).}
$$

- **下界**：[两角交换](GuardStrips/Corner.lean)让偶数阶构造多两人，奇数阶不变；按 $n\bmod20$ 的精确构造人数见论文第 2 页。34 是这族构造的最大余项，不是说全体棋盘的最优常数为 34。
- **上界**：对所有 $n\ge2$ 成立。[周期扩张](GuardStrips/ExtensionJoined.lean)在边界外增加 $2n+2$ 人，偶数阶通过选定方向多用两个交叉格。[局部不等号](GuardStrips/ExtensionTight.lean)排除扩张恰好达到密度 $3/5$，再用[模 5 余数](GuardStrips/ExtensionStrict.lean)消去最后的加法常数。
- **仍未解决**：若 $c_n=(P_n-3n^2/5)/n$，已知 $1/5\le\liminf c_n\le\limsup c_n\le2/5$。未证明极限存在，也未证明一般方板的最优线性系数。V4 的精确求值表达式不是简洁的渐近展开。

## 可以证明最优系数的一类方板

从四边向内数，写 $n=10k+s$，$20\le s\le29$。中心 $s\times s$ 不限。其余每五层一组，每个角、每层保留沿角平分线的九格（向内坐标 $|x-y|\le4$）**完全自由**，不要求重复、对称或各角相同。剩下四段直边按满、空、满、交替、交替排列。两条交替边在相同列或行同相，每组每侧独立选相位。令 $D$ 为全部直边与这类排列的最小不同格数，不计自由区。

**在 $D=0$ 类中最优值为 $3n^2/5+n/5+O(1)$；允许 $D=o(n)$ 个偏差也不能提高系数 $1/5$。** 具体地，任意合法布局的人数 $P$ 满足

$$
5P\le3n^2+n+2123+215D.
$$

所以若想把线性系数提高固定的 $\epsilon>0$，只改对角带不够，直边至少要有 $(5\epsilon n-2123)/215$ 个偏差。这不是对最优板形状的假设性断言。

证明分三步：

1. [局部规则](GuardStrips/BandLocal.lean)允许每层全部 512 个掩码，连续两层共 262,144 个状态。对四种相位[核验势函数](GuardStrips/BandCert.lean)。[贝尔曼不等式和匹配周期](GuardStrips/Band.lean)证明每角长期每十层至多 53 人，且可达到。
2. [实板读数](GuardStrips/BandGeometry.lean)定义 $B$ 为不兼容的角块数，$A$ 为总人数扣去实测角带、标准直边和全满中心后剩余的正部，$U$ 为兼容但势不等式不取等的角块数。[刚性定理](GuardStrips/BandStability.lean)给出 $10P+5U\le6n^2+2n+3406+210B+10A$。因此在上述类内逼近最优系数的布局必有 $U=o(n)$，但不必只有一种掩码序列。
3. [四角局部接口](GuardStrips/BandWindow.lean)证明非末块失败必有实际偏差。每个偏差至多影响同角两组，末组至多另算四次，所以 $B\le2D+4$，且 $A\le D$。[等人数修复](GuardStrips/BandRepair.lean)把构造中缺失的直边格补回。**形式化边界**：Lean 已验证局部接口、修复的合法性与人数、实板不等式，以及以上两项估计推出的结论。全局几何计数、构造属 $D=0$ 及极限推论见论文第 6 页，未把它们标成全自动 Lean 定理。

## 条带、圆柱与重构图

| 对象 | 已证明的结论 | Lean 入口 |
|---|---|---|
| 固定高度 $h\ge2$ | $\lambda_h=\lim_{w\to\infty}P(h,w)/w\le(3h+1)/5$，等号当且仅当 $h\equiv3\pmod5$。其余高度至少差 $1/[1040(8h+21)]$ | [极限与缺口](GuardStrips/RigidLimit.lean) · [局部缺陷](GuardStrips/RigidRadius.lean) |
| 水平环绕，$h\ge2,w\ge3$ | 达到 $(3h+1)w/5$ 当且仅当 $h=3$，或 $h\ge8$、$h\equiv3\pmod5$ 且 $w$ 偶。八行精确值 $5w-(w\bmod2)$ | [圆柱等号](GuardStrips/ExactCylinder.lean) |
| 普通条带 | $P(5q+3,w)\ge(3q+2)w-q$，$w\ge2$ | [显式布局](GuardStrips/FlatStripe.lean) |
| 八行 | $P(8,w)=5w-1$，$w\ge4$，不唯一 | [八行](GuardStrips/WiderEight.lean) |
| 九行 | $P(9,w)=\lfloor(11w-1)/2\rfloor$，$w\ge9$，恰在奇数 $w\ge11$ 唯一 | [九行](GuardStrips/WiderNine.lean) |
| 原博弈 | 两边长至少 4 时，两种棋盘染色都是可到达、两种走法均被堵死的非最优终局；方板差距 $n^2/10+O(n)$ | [终局](GuardStrips/Terminal.lean) · [可达性](GuardStrips/TerminalReach.lean) |
| 最优布局重构 | $6\times3k$（$k\ge3$）的单步重构图是超立方体；对称商有 $2^{k-2}+2^{\lfloor k/2\rfloor-1}$ 个布局 | [立方体](GuardStrips/WiderCube.lean) · [对称商](GuardStrips/WiderSymmetry.lean) |

这里的极限是**先固定高度**再让宽度增长，不能令 $h=w$ 推断方板系数。重构图不是原博弈：每步只移一人。[Mütze 中间层定理](https://arxiv.org/abs/1404.4442)给出平衡最优布局的循环遍历；Lean 证明的是从中间层循环到棋盘循环的归约，不是重证外部定理。

## 复现 v5

在仓库根目录，用锁定的 Lean 工具链和 Python 3.10+，不需要 Mathlib 或外部求解器。冷构建会枚举大表，需留出数分钟以上。

~~~bash
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/count_six.py
python -B research-notes/check.py
python scripts/structure.py 160 --straight
python scripts/structure.py 1000000 --count
~~~

最后两条分别核验直边修复版（160 阶：15,387 人，$B=A=D=0,U=4$）和按公式计算构造人数；不是大方板精确最优值。也可用 `python scripts/structure.py 100 --file board.txt` 检查自己的 100 行布局，每行 100 个 `.#` 或 `01` 字符。

- [自动构建](.github/workflows/verify.yml)和[审计](scripts/Audit.lean)区分仅含标准公理的推导与 `native_decide` 的编译求值。Python 独立核对有限数据、14–21 阶见证的合法性和人数，不把见证冒充上界证明。
- 两个局部势表取自 [Joel Cruz Cabrera 的固定版本](https://github.com/joelcanary/lattice-density-lean/tree/adc1d13eaa5744517a582f0ea95fdc5073bdd54b)，保留版权、修改说明及 [Apache-2.0 许可](docs/CABRERA-LICENSE.txt)。Lean 不导入外部证明，重新验证所需不等式。`python scripts/rigid_tables.py --fetch` 可重建这两张表；`python -B research-notes/strip_rigidity.py --fetch` 复查 1,048,576 个窗口；均核对原文件的 SHA-256。
- 新的九位带势表与上述两张表不同，由 `python scripts/band_potential.py` 独立生成。三张表均已入库，正常构建不下载它们。文中研究结果尚未经同行评审，不主张全球首证。

---

## 第四版归档：普通方板的精确求值与线性盈余

**Exact capacities and a boundary surplus on square kings graphs · v4**

[第四篇论文 · PDF](paper/exact-squares.pdf) · [LaTeX](paper/exact-squares.tex) · [Lean 主定理](GuardStrips/Capacity.lean) · [数值及布局](data/square-results.json) · [文献对照](docs/PRIOR_ART_V4.md)

普通 $n\times n$ 棋盘上，每个囚犯的横、竖、斜**板内**邻格中，囚犯不能多于守卫。记最多能放的囚犯数为 $P_n$。角、边都按实际邻居数计算，绝不首尾相连。

**本版的三个结果：**

1. 对任意正整数 $n$，给出只含普通整数运算和最高位提取的两种精确表达式。其中矩阵式在 Lean 中同时证明了「任何合法布局都不超过它」和「有布局达到它」。这不是简单的按余数分类的二次式；求值成本仍很高。
2. 用带权决策图得到下面的精确计算结果，附布局、证书生成器与独立上界检查器。相同人数的布局有些早已公开；这里重要的是判断能否再多放一人。
3. 确定增长阶 $P_n-3n^2/5=\Theta(n)$。下界由新构造给出，上界借助外部无限格密度定理。尚未确定线性项的最优系数。

| $n$ | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $P_n$ | 117 | 136 | 154 | 174 | 195 | 217 | 240 | 266 |
| $5P_n-3n^2$ | −3 | 5 | 2 | 3 | 3 | 2 | 0 | 7 |

**证据范围。** 上表均为 C++ 计算，非逐项 Lean 求值。14–18 阶完整通过独立的 Bellman 不等式上界检查；19–21 阶依赖精确求解器，已另行核对布局，未完成独立上界复核。14–20 阶还对比过两种中缝合并方法，层图与分数相同，但它们共享前半段算法。此前公开记录、检索范围和限制见[文献对照](docs/PRIOR_ART_V4.md)。这是研究稿，不主张全球优先权。

### 任意边长的表达式

取 $P_1=1$。当 $n\ge2$，以 $n$ 位掩码 $a,b,c$ 表示连续三列，$G(a,b,c)$ 判断中列所有囚犯是否满足邻居条件，$\bot$ 表示邻列不存在。令 $B=2^{n^2+1}$，$|a|$ 是置位数。设

$$
L(a,b)=G(\bot,a,b)B^{|a|+|b|},\quad
(Tv)(b,c)=B^{|c|}\sum_a G(a,b,c)v(a,b),\quad
Rv=\sum_{a,b}G(a,b,\bot)v(a,b).
$$

$$
\boxed{P_n=\left\lfloor\frac{\log_2(RT^{n-2}L)}{n^2+1}\right\rfloor}.
$$

展开后每张合法布局只贡献一次 $B^{\text{人数}}$。布局总数小于 $B$，所以数位不会进位，最高非零位的下标就是最大人数。论文第 2 页另给**不含矩阵、不递推、不取最大值**的直接乘积式，用 13 进制打包约束；其指数随面积指数增长。一般意义下，精确算法早已存在，不能将这两条表达式解读为首次能计算这个问题。

- [Digits.lean](GuardStrips/Digits.lean) 证明矩阵式最高位的意义；[Coordinates.lean](GuardStrips/Coordinates.lean) 补上从列掩码到坐标棋盘的逆向转换。`Rings.exact_square` 只用 `propext`、`Classical.choice`、`Quot.sound`。乘积式及完整计数多项式的恒等式是论文证明。
- [DiagonalModel.lean](GuardStrips/DiagonalModel.lean)、[合法性](GuardStrips/DiagonalLegal.lean)和[计数](GuardStrips/DiagonalCount.lean)给出 $5P_n\ge3n^2+n-44$（$n\ge20$）。每增加一个宽十方环，比面积的五分之三净多 4 人，只有真实边界要扣人。`Rings.linear_surplus` 中的 20–61 阶有限合法性检查使用 `native_decide`。第四篇论文第 8 页原上界当时不在 Lean 内；第五版已形式化更强的上界。见[2009 年原问与下极限](docs/LINEAR.md)。

### 复算

使用 Lean 4.37.1、Python 3.10+ 和 C++17，不用外部数学库或商业求解器。

```sh
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/surplus.py 1000000 --count
c++ -O3 -std=c++17 scripts/square.cpp -o square
c++ -O3 -std=c++17 scripts/check_certificate.cpp -o check
python scripts/reference_square.py --through 10 --compare ./square
python scripts/reproduce.py ./square ./check 15 --dir certs
```

单独运行 `./square 15 certs/p15.txt` 生成证书，`./check certs/p15.txt 15 136` 验证；输出目录需存在。大尺寸可能很慢，独立检查尤其如此。求解器实现限制为 2–24 阶，遇到编码溢出或内存不足会退出，未保证能跑完全部尺寸。`surplus.py` 的输出是**构造人数而非最优值**。

[square-results.json](data/square-results.json) 保存逐行布局、每层节点数和按 LF 统一换行的证书 SHA-256。约 150 MB 的原始证书不纳入 Git 历史。若有随附的 `square-certificates.zip`，解压至 `certs` 后可用 `python scripts/reproduce.py - ./check 15 --dir certs` 跳过生成。可将压缩包作为 GitHub Release 附件。证书格式与检查逻辑见[复核说明](docs/CERTIFICATES.md)。

---

## 前版：方板最优亏损常数与矩形精确解

**The sharp deficit for half-dependent sets on finite square kings graphs**

[第三篇论文 PDF · 9 页](paper/sharp-deficit.pdf) · [LaTeX](paper/sharp-deficit.tex) · [Lean 主定理](GuardStrips/Optimal.lean) · [全部种子](data/square-seeds.txt) · [文献和来源](docs/PRIOR_ART_V3.md)

The worst unrounded deficit from three fifths of the area is **exactly 7/5**, attained only at side 7. Every ordinary square from side 15 on admits density at least 3/5, and from side 21 on strictly more. The matching upper and lower certificates are checked by the Lean kernel, without native evaluation axioms.

## 第三篇：确定最优亏损常数

普通 $n\times n$ 棋盘的每格放囚犯或守卫，横、竖、斜相邻。每名囚犯的**板内**邻格中，囚犯不能多于守卫。记 $P(n,n)$ 为最多能放置的囚犯数。

$$
\boxed{\displaystyle \max_{n\ge1}\left(\frac{3n^2}{5}-P(n,n)\right)=\frac75}
$$

这是未取整的亏损。对每个正整数 $n$ 都有 $P(n,n)\ge\lceil(3n^2-7)/5\rceil$，并且只有 $n=7$ 使**未取整**的亏损达到 $7/5$。这不意味着别的尺寸都不能取到整化后的下界。

| 范围 | 已证明的结果 | Lean 名称（`GuardStrips.Rings.Optimal` 下） |
|---|---|---|
| 所有正整数 | 统一亏损常数 $C$ 可行当且仅当 $C\ge7/5$ | `best_constant`（以交叉相乘表述任意非负有理数）；`sharp_lower` |
| $n=7$ | $P(7,7)=28$ | `seven_exact` |
| $n\ne7$ | 亏损不超过 $1$ | `off_seven` |
| $n\ge15$ | $5P(n,n)\ge3n^2$ | `no_loss` |
| $n\ge21$ | $5P(n,n)\ge3n^2+2$ | `strict_surplus` |

**下界怎么改进？** 第二篇的每层方环恰好增加新增面积的 $3/5$，且只在最外面删四人。这次改用 32 至 41 阶内芯，分别核验内芯、普通棋盘和接缝。以 $E=5s-3n^2$ 衡量人数 $s$ 的盈余，十个内芯的 $E$ 至少为 22，扣去最外层的 20 后仍有 2。小尺寸由单独的 41 张普通棋盘覆盖。比如 $100\times100$ 构造从上一版的 5999 人提高到 **6002 人**，但这里不声称 6002 是最大值。

**上界为什么可信？** 直接在 $7\times7$ 上，用六个 $3\times3$ 窗口的二次不等式，把八种对称变换全部相加，二次项消去，得到 $480s\le13872$。整数性给出 $s\le28$，隔行全满可取等。由此排除所有更小的常数，实数情形也直接成立。无需用七行转移程序的原生计算结果。

### 快速复现

项目固定 Lean 4.37.1，Python 3.10+，均不依赖额外数学库。下列命令从项目根目录执行：

~~~sh
lake build GuardStrips.Optimal
python scripts/optimal.py
python scripts/weights.py
python scripts/optimal.py 37
python scripts/optimal.py 1000000 --count
~~~

不带边长时核验全部有限数据；给出边长时生成并逐格检查棋盘（`#` 为囚犯）；`--count` 仅用公式计算**构造人数**，不分配整张棋盘。完整项目用 `lake build`，随后 `lake env lean scripts/Audit.lean`。第三篇用 `tectonic paper/sharp-deficit.tex` 重排。

- [Optimal.lean](GuardStrips/Optimal.lean)：归纳、计数和最优常数；[SevenBound.lean](GuardStrips/SevenBound.lean)：独立的七阶上界证书。
- [Seeds.lean](GuardStrips/Seeds.lean) 与 [SeedCheck.lean](GuardStrips/SeedCheck.lean)：位掩码、真实边界和接缝检验。[Sharp.lean](GuardStrips/Sharp.lean) 还通过 `legal_to_valid` 桥接坐标与列掩码模型，给出另一条依赖旧七行证书的证明。
- [optimal.py](scripts/optimal.py) 与 [weights.py](scripts/weights.py)：重算布局和局部证书。`best_constant`、`seven_exact` 和尾部定理只报告 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。

[IPW 预印本第 5 页](https://arxiv.org/pdf/math/0608140v1#page=5)已经提出问题并报告 $n\le35$ 的数值检验；这里的重点是**全尺寸证明**。第三版尚未给出任意边长的精确容量公式，第四版补上了精确但计算量很大的求值式。研究稿未经同行评审，文献检索不能保证全球首证。后面两节保留历史结果及命令；`scripts/rings.py` 是第二篇的旧构造。

---

## 第二篇：方板有界亏损与七行精确公式（历史版本）

**Half-dependent sets in kings graphs · Lean 4 and two research notes**

[新论文 PDF · 6 页](paper/bounded-deficit.pdf) · [LaTeX](paper/bounded-deficit.tex) · [Lean 主定理](GuardStrips/Square.lean) · [文献与数据来源](docs/PRIOR_ART_V2.md) · [第一篇论文](paper/guard-strips.pdf)

On every ordinary square of side $n\ge1$ we construct a half-dependent set of size at least $\lceil(3n^2-12)/5\rceil$. This proves the bounded-deficit part of Conjecture 1 in [Ionascu, Pritikin & Wright (arXiv version, p. 5)](https://arxiv.org/pdf/math/0608140v1#page=5). The square theorem is checked by the Lean kernel without native evaluation axioms. We also give a seven-row formula and an explicit eventual-periodicity bound for each fixed height.

### 旧版方板的证明要点

棋盘没有环绕边。每格是囚犯或守卫，横、竖、斜都算相邻。每名囚犯在**实际存在**的邻格中，看到的囚犯不能多于守卫。记 $P(h,n)$ 为最多能放下的囚犯数。

**方板定理。** 对每个正整数 $n$，

$$
P(n,n)\ \ge\ \left\lceil\frac{3n^2-12}{5}\right\rceil.
$$

原猜想的第二部分问能否将相对 $3n^2/5$ 的亏损控制在一个与边长无关的常数内。这里取 $C=12/5$。这比只证明密度极限为 $3/5$ 更具体：即使每条边都损失与边长成正比的人数，密度仍然可能趋于 $3/5$。这是**单侧构造下界**，不是精确容量，也没有证明常数最优。[已有的无限格密度结果](https://github.com/joelcanary/lattice-density-lean)不作为本项目的新贡献。

**为什么损失不会随方板增大？** 对 $n\ge22$，从边长 12 到 21 的十种内芯中选一种，一圈圈向外扩张。每圈宽 5，边长从 $m-10$ 增至 $m$，恰好增加 $12m-60$ 名囚犯，即新增面积的 $3/5$。所有内圈都保留完整，只在最外圈移去四名囚犯。内芯相对于 $3/5$ 至少多出 $8/5$，合计至多亏损 $4-8/5=12/5$。更小的棋盘单独提供布局。构造不要求求解器；论文第 2 页展示奇偶两种实例，第 4 页列出全部种子。

**为什么只需要检查到 33？** 对 $n\ge34$，若一个格子离边界至少 6 格，其整个邻域可平移至去掉外圈的棋盘；靠近边界的邻域则可保持奇偶性移至边长 $n-2$ 的棋盘。两个归约同时对内嵌板和真实边界板证明。Lean 对有限基例逐格核验，再做强归纳；这不是从有限样本外推。

| 新结果 | 对应代码及证据 |
|---|---|
| 任意方板的构造、合法性、计数 | [定义](GuardStrips/RingModel.lean) · [有限基例](GuardStrips/RingBase.lean) · [归纳步](GuardStrips/RingStep.lean) · [计数](GuardStrips/RingCount.lean) · [合并定理](GuardStrips/Square.lean) `GuardStrips.Rings.bounded_deficit` |
| 七行精确解：$n\ge15$ 时 $P(7,n)=\lfloor(25n-3)/6\rfloor$；严格矩形 $n>7$ 仅 $n=9$ 的最优布局唯一 | [Seven.lean](GuardStrips/Seven.lean) `height7` 覆盖 $n\ge2$，`rectangle_seven` 给出长板公式；[独立位集核验](scripts/seven.py) |
| 任意固定行数 $h$，从某个 $a$ 起，宽度每增加 $p>0$，容量增加固定的 $d$，唯一性不变；$a+p\le3+(2h+3)^{4^h}$ | [Period.lean](GuardStrips/Period.lean) `eventual_periodicity`；[分差界](GuardStrips/Gap.lean) |
| 固定行数、固定非负整数 $q$，比最优值恰少 $q$ 人的布局数有有理生成函数 | 第二篇论文推论 4，纸笔证明，**未形式化** |

### 复现第二篇

使用项目指定的 Lean 4.37.1 和 Python 3.10+。下列前三条分别构建方板证明、打印并验证一个实例（`#` 表示囚犯）、复核七行公式。完整项目的构建和公理审计命令见下文。

~~~sh
lake build GuardStrips.Square
python scripts/rings.py 31
python scripts/seven.py
~~~

如需重新排版，执行 `tectonic paper/bounded-deficit.tex`。方板定理和固定高度周期定理仅依赖 `propext`、`Classical.choice` 与 `Quot.sound`。七行有限证书使用 `native_decide`。两篇均为未经同行评审的研究稿，检索不能保证全球首创。方板种子的出处、已有的更强个别实例及检索限制见[补充记录](docs/PRIOR_ART_V2.md)。

---

## 第一篇：窄矩形棋盘的精确解（原版结果）

**Maximum configurations of Prisoners and Guards on narrow rectangles**

[英文论文 PDF · 5 页](paper/guard-strips.pdf) · [LaTeX](paper/guard-strips.tex) · [Lean 入口](GuardStrips.lean) · [检索记录](docs/PRIOR_ART.md)

We determine the capacities of four- and six-row rectangles, classify uniqueness for heights through six, and count every six-row optimum. For widths $3k$ with $k\ge3$, two three-column blocks generate **all** optimal six-row boards. The Lean 4 proofs and the independent Python checks need no third-party mathematical library.

## 问题与答案

在 $h\times n$ 棋盘上，每格放一名囚犯或守卫。横、竖、斜相邻，边界不环绕。每名囚犯的邻格中，守卫不能少于囚犯。$P(h,n)$ 是最多能放置的囚犯数；$C(h,n)$ 是达到这个最大值的布局数。按固定坐标计数，不把不同的镜像、旋转结果合并，也不考虑玩家颜色或落子顺序。

[Bullington、Eroh、Winters（2014，2015 修订）](https://cs.uwaterloo.ca/journals/JIS/VOL17/Eroh/eroh4.pdf)的定理 3、4 对四行给出上下界，定理 6 对六行给出下界。第 7 节问最优布局是否唯一。这里确定这两种高度的最优值，并回答短边不超过 6 的严格矩形上的唯一性问题。

### 1. 最大囚犯数

对所有 $n\ge4$，用 $[A]$ 表示条件成立时取 1、否则取 0：

$$
P(4,n)=\left\lfloor\frac{9n+4}{4}\right\rfloor+[n\bmod 8=3]-[n\in\{4,12\}],
\qquad
P(6,n)=\left\lfloor\frac{11n}{3}\right\rfloor.
$$

四行的例外不能省略。例如 $P(4,4)=9$、$P(4,12)=27$，两者相差 18，但 $P(4,20)=46$，后一次竟相差 19。只从最优数值的前几项猜周期会出错。

### 2. 六行：有多少种最优布局？

对每个整数 $k\ge3$：

| 宽度 $n$ | $P(6,n)$ | $C(6,n)$ |
|---|---:|---:|
| $3k$ | $11k$ | $2^k$ |
| $3k+1$ | $11k+3$ | $2^{k-2}(9k^2+31k+32)$ |
| $3k+2$ | $11k+7$ | $2^k(3k+4)$ |

宽度 6、7、8 的最优布局数分别为 8、130、44。不能把第一行的计数公式直接套到 $6\times6$。

**结构定理。** 当 $k\ge3$ 时，$6\times3k$ 上的每一种最优布局都由下列两种块任意拼接 $k$ 次得到，反之亦然。P 表示囚犯，G 表示守卫。

~~~text
 A     B        A   B   A
PPP   PPP      PPP PPP PPP
GGG   GGG      GGG GGG GGG
PPP   PGP      PPP PGP PPP
PGP   PPP      PGP PPP PGP
GGG   GGG      GGG GGG GGG
PPP   PPP      PPP PPP PPP
~~~

原文图 18 已给出块 A，块 B 是它的上下翻转。每块首尾列相同，所以混合拼接也合法；每块有 11 名囚犯。**穷尽性**来自精确计数：这 $2^k$ 种拼法互不相同，数量恰好等于全部最优布局数。例：$6\times9$ 棋盘的上限是 33，共 8 种最优布局。上图右侧是其中一种。

### 3. 哪些严格矩形只有一种最优布局？

以下只列 $n>h$，不把正方形混入此表。Lean 定理覆盖每个 $n\ge2$。

| 行数 $h$ | 恰有一种最优布局的宽度 $n$ |
|---:|---|
| 1 | 3 的倍数 |
| 2 | 3、5、7 |
| 3 | 全部 $n>3$ |
| 4 | 仅 5 |
| 5 | 7、10 以及所有 $n\ge12$ |
| 6 | 没有 |

## 为什么有限计算能证明无限多种宽度？

每个状态记录最后两列。新添一列后，原来最后一列的所有邻居才齐备，恰好可以验算这一列。程序对每个状态分别记录可达性、最优分数和最优解是否唯一。完整状态表的相等比只检查全局最大值强得多：

- 四行：宽度 27 的整张表等于宽度 19 的表中所有可达分数加 18，唯一性不变。
- 六行：宽度 13 的整张表等于宽度 10 的表中所有可达分数加 11，唯一性不变。
- 所有候选分数同加常数，不会改变优劣或并列关系。Lean 证明上述等式逐列传递，配合有限初值，覆盖任意长度。
- 精确计数不直接重复。对六行宽度 $16,19,22,25$ 的四张表，逐一核验全部 $4096$ 个位置的可达性、分数偏移，以及最优前缀数满足的线性等式。再证明合并与添列保持该关系，得到对 $n\ge16$ 成立的递推（记 $c_n=C(6,n)$）：

$$
c_{n+9}+12c_{n+3}=6c_{n+6}+8c_n.
$$

三条闭式满足同一递推并匹配初值。Lean 还证明精确计数对应一个**无重复且包含所有最优布局**的列表，而不是只认证某个程序的输出数字。

## 复现

使用 [elan](https://github.com/leanprover/elan) 和 Python 3.10+。项目锁定 Lean 4.37.1，只用标准发行版，不依赖 Mathlib 或 Python 第三方包。在项目根目录执行：

~~~sh
lake build
lake env lean scripts/Audit.lean
python scripts/verify.py
python scripts/count_six.py
~~~

在 Windows PowerShell 中，也可以运行 `.\scripts\verify.ps1`。该脚本会在当前会话找不到 Lake 时临时检查 `$HOME\.elan\bin`。首次使用 elan 需要获取工具链。论文 PDF 已随附；若需重排，在项目根目录执行 `tectonic paper/guard-strips.tex`。

| 内容 | 源码与主要定理 |
|---|---|
| 棋盘语义 | [Board.lean](GuardStrips/Board.lean)：`Valid`、`score`、`Result`；列的最低位是顶行，列表从最右列起存储 |
| 最优值与唯一性 | [Best](GuardStrips/Best.lean)、[Transfer](GuardStrips/Transfer.lean)、[Certificate](GuardStrips/Certificate.lean)：`finish_spec`、`propagate`、`certified` |
| 论文定理 1、3 | [Results.lean](GuardStrips/Results.lean)：`rectangle_four`、`rectangle_six`、`height1` 至 `height6` |
| 精确计数语义 | [Exact](GuardStrips/Exact.lean)、[Census](GuardStrips/Census.lean)：`Exact.census_of_close` |
| 四表递推与闭式 | [Recurrence](GuardStrips/Recurrence.lean)、[CountArithmetic](GuardStrips/CountArithmetic.lean)、[Six](GuardStrips/Six.lean)：`Exact.answer_formula` |
| 论文定理 2、推论 4 | [Blocks.lean](GuardStrips/Blocks.lean)：`Exact.six_census`、`Exact.six_triples`、`Exact.six_plus_one`、`Exact.six_plus_two`、`Exact.classification` |
| 独立实现 | [verify.py](scripts/verify.py) 逐个邻格比对局部规则、穷举小棋盘并自动寻找整表重复；[count_six.py](scripts/count_six.py) 验算整向量、计数初值和块拼接 |

**证明的信任范围。** 无 `sorry`、`admit` 或手写公理。第一篇的八个有限计算引理和第二篇的七行证书使用 [`native_decide`](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)，依赖 Lean 的编译器和运行时；这部分不是仅由内核归约完成的证明。[Audit.lean](scripts/Audit.lean) 可查看具体依赖。归纳、状态语义和递推保持性不依赖这些原生求值引理。Lean 不读取 Python 结果。

## 文献与投稿状态

截至 2026-12-17，在[列明的检索范围](docs/PRIOR_ART.md)内未发现覆盖这里四行、六行任意长度公式及六行分类的同等结果。单行计数、部分高度的容量和若干正方形结果已有文献；[Kong 的预印本第 8 节](https://arxiv.org/abs/2612.21917v1)已用相邻两行转移计算正方形，不能把转移方法本身当作首创。

这是 AI 生成、未经同行评审的研究稿。检索不能证明全球首创，亦未解决任意高度、按对称性取商或双色博弈的全部问题。公开提交前请复核引文、作者责任和目标平台的 AI 披露要求。

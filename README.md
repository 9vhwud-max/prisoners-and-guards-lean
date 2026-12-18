# 囚犯与守卫：普通方板的精确求值与线性盈余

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
- [DiagonalModel.lean](GuardStrips/DiagonalModel.lean)、[合法性](GuardStrips/DiagonalLegal.lean)和[计数](GuardStrips/DiagonalCount.lean)给出 $5P_n\ge3n^2+n-44$（$n\ge20$）。每增加一个宽十方环，比面积的五分之三净多 4 人，只有真实边界要扣人。`Rings.linear_surplus` 中的 20–61 阶有限合法性检查使用 `native_decide`。论文第 8 页的上界不在 Lean 内。见[2009 年原问与下极限](docs/LINEAR.md)。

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

[IPW 预印本第 5 页](https://arxiv.org/pdf/math/0608140v1#page=5)已经提出问题并报告 $n\le35$ 的数值检验；这里的重点是**全尺寸证明**。本项目不是任意边长的精确容量公式。研究稿未经同行评审，文献检索不能保证全球首证。后面两节保留历史结果及命令；`scripts/rings.py` 是第二篇的旧构造。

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

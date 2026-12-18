# 方板最优亏损常数：有限证据与构造种子

**复核日期：2026-12-17。** 本文补充[猜想出处、相关工作和早期种子](PRIOR_ART_V2.md)。只讨论普通方板，邻居限于板内，不使用环面数据。

## 为什么常数不能小于 7/5

设 $P(n,n)$ 为合法布局的最大占格数，$D(n)=3n^2-5P(n,n)$。要求 $P(n,n)\ge 3n^2/5-C$ 对每个正整数 $n$ 成立，等价于要求每个 $D(n)\le 5C$。

[Ionascu、Pritikin 与 Wright（IPW），arXiv v1 第 10 页表 1](https://arxiv.org/pdf/math/0608140v1#page=10)通过二元整数规划给出 $1\le n\le11$ 的精确值。[OEIS A103139](https://oeis.org/A103139) 的[数表](https://oeis.org/A103139/b103139.txt)与此一致。特别地，

$$
P(7,7)=28,\qquad D(7)=3\cdot49-5\cdot28=7.
$$

因此 **$C\ge7/5$**。这里必须用到 7 阶的**上界**；单有一个放下 28 枚的例子不能推出这一结论。若证明 $5P(n,n)\ge3n^2-7$ 对所有正整数成立，便确定了最优常数，无须求出每一阶的精确容量。

这个候选值本身并非新发现：[IPW 第 5 页 Conjecture 1 之后](https://arxiv.org/pdf/math/0608140v1#page=5)已报告在 $n\le35$ 的范围内计算验证了它。该猜想第二项只要求存在某个常数，并未声称已证明 $7/5$ 对所有阶有效。检索范围内未找到更大的必要亏损，亦未找到此前已将该有限验证推广至所有正整数的证明。

## 重点尺寸

| $n$ | 可复核的 $P(n,n)$ 信息 | 推出的 $D(n)$ | 依据 |
|---:|---:|---:|---|
| 7 | $=28$ | $=7$ | IPW 表 1 |
| 10 | $=59$ | $=5$ | IPW 表 1 |
| 12 | $=86$ | $=2$ | OEIS 注释给出下界；另运行下述精确搜索 |
| 13 | $=102$ | $=-3$ | 同上 |
| 14 | $=117$ | $=3$ | VerifyHash 297 报告精确值，本次复核了其布局 |
| 17 | $\ge174$ | $\le-3$ | VerifyHash 299 |
| 22 | $\ge291$ | $\le-3$ | VerifyHash 305，优于 299 的 290 |
| 27 | $\ge440$ | $\le-13$ | VerifyHash 300 |

**复算说明。** OEIS 此次所见的精确项止于 11，后续注释是下界。VerifyHash 297 提到另一个 12、13 阶数据集，但未在下述仓库快照中找到该独立目录。为避免只凭转述，本次直接在 297 发布目录中使用[原始 Python 校验器](https://github.com/verifyhash/combinatorial-designs/blob/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/297-kings-half-dependence-a103139-n14/verify_kings_half_dependence.py)的通用函数，调用方法如下（保存为同目录的独立脚本）：

~~~python
from verify_kings_half_dependence import exact_max

if __name__ == "__main__":
    for n in (7, 10, 12, 13):
        print(n, exact_max(n))
~~~

略去进度行，得到依次为 `7 28`、`10 59`、`12 86`、`13 102`。程序按行逐格填板，记录最近 $2n+2$ 格的占用状态；一个格子的邻居齐全时检查该格，相同状态只保留最大得分。这是外部程序的计算证据，不是本项目对 12、13、14 阶最优性的 Lean 证明，也不是确定常数所必需的额外假设。

## VerifyHash 种子清单与许可

下表列出本次核对的普通棋盘，包括直接采用的种子及候选种子；数对为 **边长 : 枚数**。链接固定到所查的 [VerifyHash 仓库快照](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases)。每个发布目录下的文件名为 `sets/n{边长}_k{枚数}.txt`，从上至下逐行读取，`K` 为占用，转成行掩码时最低位在最左。使用这些棋盘不构成对原有限下界的改进。

| 发布目录及原始棋盘 | DOI | 本次选取的棋盘 |
|---|---|---|
| [297](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/297-kings-half-dependence-a103139-n14/sets) | [数据集](https://doi.org/10.5281/zenodo.25223235) | 14 : 117 |
| [298](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/298-kings-half-dependence-a103139-n16-lower-bound/sets) | [数据集](https://doi.org/10.5281/zenodo.25234470) | 16 : 154 |
| [299](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/299-kings-half-dependence-a103139-n17-n25-lower-bounds/sets) | [数据集](https://doi.org/10.5281/zenodo.25234503) | 17 : 174，19 : 217，20 : 240，23 : 320，25 : 377 |
| [300](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/300-kings-half-dependence-a103139-n24-n36-lower-bounds/sets) | [数据集](https://doi.org/10.5281/zenodo.25234519) | 24 : 346，26 : 407，27 : 440，28 : 472，30 : 542，32 : 617，33 : 658，34 : 696，35 : 740 |
| [305](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/305-kings-half-dependence-a103139-n22-k291/sets) | [数据集](https://doi.org/10.5281/zenodo.25234642) | 22 : 291 |
| [306](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/306-kings-half-dependence-a103139-n29-k508/sets) | [数据集](https://doi.org/10.5281/zenodo.25234697) | 29 : 508 |
| [312](https://github.com/verifyhash/combinatorial-designs/tree/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/312-kings-half-dependence-a103139-n31-n36/sets) | [数据集](https://doi.org/10.5281/zenodo.25234857) | 31 : 580，36 : 782 |

## 本版实际使用的布局与改动

本版的 [51 张布局](../data/square-seeds.txt)和论文附录是完整证书，无需重新运行优化器。`ordinary` 是独立方板，`core` 是允许被包在方环内部的内芯，不能混用。

- 1–13 阶沿用 [V2](PRIOR_ART_V2.md) 的小棋盘，替换了 4、10、12 阶。4 阶由枚举给出，10 阶用 HiGHS 二元整数规划寻找可行布局，12 阶用上述 VerifyHash 297 位平面搜索的本地单进程改写加回溯取出 86 人见证。后两种方法只用于找布局。
- 15、21 阶分别使用 [Howard、Ionascu 与 Woolbright 2009 年论文第 17 页](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=17)的[图 15](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/15by15.eps)及[图 16](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/21by21.eps)的占格集合。18 阶使用 [IPW 定理 1 的宽五构造](https://arxiv.org/pdf/math/0608140v1#page=6)。
- 14、16、17、19、20、22–36 阶的普通板直接使用上表对应尺寸的布局。33、35、36 阶内芯与普通板相同；32、34 阶内芯以及 37–41 阶内芯按下述方式构造。37–41 阶普通板由对应内芯进行四次最外删除得到；每一张均在真实边界下独立复核。
- 额外的角部修改来自局部二元优化与旋转、平移后的手工组合。先固定窗口外的格子，再在窗口及其邻域施加合法约束，目标是增加人数。搜索只用于发现，不参与 Lean 推理。

下列记录中，$V_m$ 是上表的普通板。$F(B)$ 是在 $B$ 外加完整的、没有删格的宽五方环。$T_m$ 是翻转列中所列坐标（从 0 起，先横后纵）；每一项均以其**当前边长**为坐标系。$B_{28},B_{30}$ 是中间布局，不是普通棋盘。可由这些差异和上游文件重建最终种子。

~~~text
B28 = T28(V28) : (25,0) (27,0) (25,1) (27,26)
B30 = T30(V30) : (1,0) (3,0) (5,0) (26,0) (27,0) (28,0) (2,1) (4,1)
                 (0,2) (1,2) (29,26) (0,27) (1,27) (29,27) (29,28) (0,29)
R32 = T32(V32) : (31,0) (29,30) (31,30) (29,31)
R34 = T34(V34) : (33,0) (31,32) (33,32) (31,33)
R37 = T37(F(V27)) : (30,4) (31,4) (28,5) (30,5) (29,6) (31,6) (30,7)
                    (6,29) (5,30) (7,30) (6,31) (8,31) (5,32) (6,32)
R38 = T38(F(B28)) : (5,31) (6,31) (6,32)
R39 = T39(F(V29)) : (32,4) (33,4) (29,5) (30,5) (32,5) (29,6) (31,6) (33,6) (32,7)
R40 = F(B30)
R41 = T41(F(V31)) : (34,4) (35,4) (32,5) (34,5) (33,6) (35,6) (34,7)
~~~

**34 阶芯是改编，不是新的普通棋盘纪录。** [300 的 34 阶原板](https://github.com/verifyhash/combinatorial-designs/blob/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/releases/300-kings-half-dependence-a103139-n24-n36-lower-bounds/sets/n34_k696.txt)有 696 人。四处翻转后得到 698 人的内芯。右上角有两个占用邻居，若独立使用会超过角格上限 1。因此不能据此声称普通棋盘有 698 人的下界。

## 证明与外部数字的区别

本版 `Optimal.best_constant` 直接用 [SevenBound.lean](../GuardStrips/SevenBound.lean) 在 7 阶用六个局部二次不等式证明上界。系数由线性规划搜索后转成整数，核验不依赖优化器。所有种子、拼接、无穷归纳、计数和 7 阶上界均通过 Lean 内核，**不需要假定表中的任何外部最优值**。依赖文献的额外判断仅包括：若采用 $P(10,10)=59$，排除七阶后的亏损常数 1 也不能再降；若采用 $P(14,14)=117$，则 15 是所有更大方板均不亏损的最早起点。这两个外部上界没有在本版形式化。

**检查和许可。** 本次复核了以上七个目录中共 24 个普通棋盘文件，包括被后来数据取代的较弱版本。对每个文件核对了 Git 对象标识、边长、字符集、占格数及每个占格的板内邻居不等式。七个目录各自的 `LICENSE` 均与本项目附带的 [VerifyHash 许可原件](VERIFYHASH-LICENSE.txt)逐字节相同：MIT License，Copyright (c) 2026 VerifyHash。此说明仅涉及这些引用及改编所依据的 VerifyHash 数据。

## 检索限制

在[前次文献核查](PRIOR_ART_V2.md)基础上，补查了 OEIS A103139 正文、注释、数表，IPW 原表与猜想段落，GitHub 公开提交和 VerifyHash 的递归目录树，以及 DataCite 的 A103139 和 12、13 阶数据集关键词。另以 `"half-dependent" "7/5" "kings"`、`"Woolbright sequence" "lower bound" "3/5"`、`"kings-half-dependence-a103139-n12-n13"` 等检索网页。Zenodo 直接搜索接口此次返回 HTTP 400；通过 DOI 元数据、仓库和指定原文件交叉核对。数据库与网页检索不能排除其他措辞、尚未索引或未公开的成果。

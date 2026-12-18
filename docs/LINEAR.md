# 普通方板的正线性盈余：2009 年原问与文献核查

**检索日：2026-12-17。** 令 $P(n)=P(n,n)$ 为普通 $n\times n$ 棋盘上合法囚犯的最大人数，即 [OEIS A103139](https://oeis.org/A103139)。邻接按王步，只计板内邻格。对 $n\ge 3$，被占的角格、非角边格、内部格分别至多有 $1,2,4$ 个被占邻格。

**结论。** 对每个 $n\ge 20$，本项目构造了合法布局，证明

$$
5P(n)\ge 3n^2+n-44,\qquad
\liminf_{n\to\infty}\frac{P(n)-3n^2/5}{n}\ge\frac15>0.
$$

这回答了下面的正线性盈余问题。它不是 $P(n)$ 的精确公式，也不说明 $1/5$ 是最优系数。在所查资料中未找到此前对普通方板全体充分大边长证明严格正下极限的结果。

## 原问在哪一版？

Timothy Howard、Eugen J. Ionascu、David Woolbright（HIW），[*Introduction to the “Prisoners and Guards” Game*，JIS 12 (2009), Article 09.1.3，第 16 页 §6](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=16)，讨论边界效应后写道：

> It seems to be possible to construct a sequence of arrangements for which
>
> $
> \liminf_{n\to\infty}\frac{P(n)-3n^2/5}{n}>0.
> $

这是作者提出的可能性，**不是编号猜想**。[第 17 页图 15、16](https://cs.uwaterloo.ca/journals/JIS/VOL12/Ionascu/ionascu.pdf#page=17)分别在 $15\times15$、$21\times21$ 上放下 136、266 人。两张图的归一化盈余均为 $1/15$，并不要求这两张图最优。有限个例子，甚至只覆盖无穷多个特殊边长的例子，都不能给出公式中对全序列取的下极限。

**两个容易混淆的断言。** 同文第 17 页另有明确猜想 $P(n)=3n^2/5+O(n)$，它不规定误差的符号。[较早的 arXiv:0801.0833，第 13–14 页 §5](https://arxiv.org/pdf/0801.0833#page=13)也有这个误差阶猜想，但该节未见上述正下极限公式。引用正线性问题时应指向 2009 年期刊版第 16 页。

## 为什么构造给出了严格正的下极限？

记 $W(n)$ 为[具体布局](../GuardStrips/DiagonalModel.lean)的人数。宽十的完整方环边长从 $n-20$ 增至 $n$ 时，新增

$$
24n-236=\frac35\bigl(n^2-(n-20)^2\bigr)+4
$$

人。每增加 20 个边长单位，超过面积基准的部分就增加 4 人。**最外层**才需为真实边界删去 4 人（奇数阶）或 8 人（偶数阶），而不是每环都删。由于 $n$ 与 $n-20$ 同奇偶，最外层的修正不会累积。

从 $20,\ldots,39$ 阶的 20 对种子出发便覆盖所有 $n\ge20$。具体地，令 $s\in\{20,\ldots,39\}$ 与 $n$ 模 20 同余，$c_s$ 表示相应的最外层删除数。逐行统计[种子掩码](../GuardStrips/DiagonalModel.lean)的置位数，可核对普通种子人数等于内芯种子人数减去 $c_s$。因此 $d_s=3s^2+s-5W(s)$ 满足：

~~~text
s    20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39
d_s  35 34 44 20 37 20 34 34 35 27 35 29 44 30 37 25 34 34 35 32
~~~

逐环相加给出 $5W(n)=3n^2+n-d_s$。所以这族布局自身的归一化盈余趋于 $1/5$。对于最大人数只需用 $d_s\le44$：

$$
\frac{P(n)-3n^2/5}{n}
\ \ge\ \frac{W(n)-3n^2/5}{n}
\ \ge\ \frac15-\frac{44}{5n}.
$$

例如 $n\ge45$ 时统一下界已严格为正。取下极限即得结论。这里用的是对所有大 $n$ 的逐项不等式，没有假设最大人数的归一化盈余收敛。

**核验范围。** [DiagonalCount.lean](../GuardStrips/DiagonalCount.lean) 的 `frame_count` 给出每环人数，`painted_lower` 直接证明带 44 的整数不等式，不需要另行信任上表。[DiagonalLegal.lean](../GuardStrips/DiagonalLegal.lean) 的 `square_legal` 证明普通布局合法：`checked` 使用一次 `native_decide` 检查 $20\le n\le61$ 的两类布局；其余大小按局部窗口剥去一环或缩短两格归纳。上表、对构造族的等式及实数极限推导是本文的算术说明，不将其列为单独的 Lean 定理。

## 相近的公开结果

| 来源 | 与正线性盈余的关系 |
|---|---|
| Ionascu、Pritikin、Wright，[arXiv:math/0608140v1，第 5–6 页 Conjecture 1、Theorem 1](https://arxiv.org/pdf/math/0608140v1#page=5) | 猜想的一项是 $P(n)\ge3n^2/5-C$，即**亏损**有常数上界；它至多直接推出归一化盈余的下极限非负。已证分余数构造在 $n\equiv3\pmod5$ 时多 $3/5$ 人，其他类有线性损失。参见[版次核对](PRIOR_ART_V2.md)。 |
| Bullington、Eroh、Winters，[JIS 17 (2014)，第 18 页 Theorem 8](https://cs.uwaterloo.ca/journals/JIS/VOL17/Eroh/eroh4.pdf#page=18) | 方板部分转述上述分余数下界；窄矩形的定宽结果不适用于两边同时趋于无穷的方板。 |
| Joel Cruz Cabrera，[无限方格的 Lean 证明](https://github.com/joelcanary/lattice-density-lean)；k-irona，[Left to Solve 的 A101201 证明](https://github.com/lefttosolve2/open-math-agents/pull/82575) | 前者的每个占点至多有四个被占邻格的条件对应无限格最大上密度 $3/5$，后者研究[环面](https://oeis.org/A101201)。二者都没有普通棋盘的真实边角。反过来，在普通棋盘副本之间隔一行和一列空格作周期平铺，应用无限格上界即得 $P(n)\le3(n+1)^2/5$。配合既有的线性损失下界即可得到 HIW 的 $O(n)$ 误差阶，不能据此推出正线性盈余。 |
| VerifyHash，[A103139 数据集汇总](https://github.com/verifyhash/combinatorial-designs/blob/3126a33581bd1ee03874f19741b1e1cd1a8d90b8/README.md#L58)及[本项目的逐项核对](PRIOR_ART_V3.md) | 已有不少比本构造同阶更好的有限布局。例如[36 阶 782 人](https://doi.org/10.5281/zenodo.25234857)，而上表给出 $W(36)=778$。统一下界并非每一阶的新纪录。 |
| Yixiang Kong，[arXiv:2612.21917（2026-12-14）](https://arxiv.org/abs/2612.21917)与[配套 Lean 仓库](https://github.com/YixiangKong/prisoners-and-guards) | 回答同一节中的**博弈胜负**问题，包括四、五阶的后手胜和一般开局性质。双方最优对弈的终局人数与静态最大合法人数是不同量。 |

## 如何检索，哪些结论不能作出

本次在[上一轮检索](PRIOR_ART_V2.md)基础上复查以下来源。列出查询式是为便于复跑；结果会随索引变化。

- **arXiv**：API 查 `all:"prisoners and guards"`、`all:"kings" AND all:"k-dependence"`、`all:"half-dependent" AND all:"board"`。第一项返回 HIW 预印本和 Kong 新稿；另对照期刊原文，避免把两个版本混作同一出处。
- **OpenAlex、DataCite**：查 [HIW 被引记录](https://api.openalex.org/works?filter=cites:W2116544312)和 [IPW 被引记录](https://api.openalex.org/works?filter=cites:W1849334364)，以 `"half-dependent" "kings"`、`"prisoners" "guards" "Woolbright"`、`"half domination" "kings"` 查相关题录，另查 [DataCite A103139](https://api.datacite.org/dois?query=A103139)。HIW 的被引接口当时只列矩形论文，关键词检索又找到 Kong 新稿，说明**不能仅靠引用数判断**。
- **GitHub、OEIS 与网页**：仓库检索 `"A103139" in:readme`、`"Woolbright" "kings" in:readme`、`"Ionascu" "prisoners" in:readme`；在 `lefttosolve2/open-math-agents` 的公开 issue 和 PR 中分别查 `A103139`、`A101201`，前者未命中，后者命中两项。查 OEIS 序列说明，并组合检索 `"Woolbright" "P(n)" prisoners kings graph liminf`、`"half-dependent" "kings" "3/5" finite square` 等。

以上是截至检索日可见的原文、题录、仓库说明和部分证明文件，不是对所有平台或全部代码的全文穷举。接口可能限流，索引可能漏收；未重新构建外部 Lean 仓库。不能排除不同术语、未被索引、晚近上传或尚未公开的独立证明。

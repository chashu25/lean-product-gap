# 把两个整数合起来分解，最多能省多少个因子？

[English](README.md) · [原问题](https://mathoverflow.net/q/298441) · [Lean 主定理](ProductGap.lean)

**答案：没有上限。** 而且用同一条公式就能得到节省量趋向无穷大的一族整数对。

允许使用的因子为 $2/1,3/2,4/3,\ldots$，每个都可以重复使用。把正整数 $n$ 写成这些因子的乘积，所需的最少个数记为 $f(n)$。这个最小值存在，因为从 $2/1$ 一直乘到 $n/(n-1)$ 就得到 $n$；对 $1$ 取空乘积。

例如 $5$ 和 $13$ 分别需要 $3$ 个和 $5$ 个因子，合起来的 $65$ 只需要 $7$ 个：

$$
5=2^2\cdot\frac54,\qquad 13=2^3\cdot\frac32\cdot\frac{13}{12},\qquad 65=2^6\cdot\frac{65}{64}.
$$

为什么 $13$ 不能只用四个因子？如果四个都是 $2$，乘积是 $16$；只要其中一个不是 $2$，乘积至多是 $2^3\cdot(3/2)=12$。其余两个最小值由每个因子至多是 $2$ 立即得到。所以这组数恰好省了一个因子。原题问的是：**不管选什么数，能省下的个数是否总被某个常数限制？**

## 证明

**第一步：让两个最小值可以精确计算。** 取整数 $m\ge1$，令

$$
x_m=2^m+1,\qquad y_m=2^{2m}-2^m+1,\qquad x_my_m=2^{3m}+1.
$$

对任意非负整数 $a$，最多用 $a$ 个因子只能乘到 $2^a$；补上 $(2^a+1)/2^a$ 恰好得到 $2^a+1$。所以 $f(2^a+1)=a+1$。因此

$$
f(x_m)+f(y_m)-f(x_my_m)=f(y_m)-2m.
$$

要证明这个差趋向正无穷，只需说明：给定任意非负整数 $B$，最多只有有限多个 $m$ 能用不超过 $2m+B$ 个因子表示 $y_m$。

**第二步：如果分解很短，绝大多数因子只能是 $2$。** 反设有无穷多个这样的 $m$。对每个这样的 $m$ 选一组短分解，记里面有 $t$ 个 $2$，其余 $r$ 个因子都至多为 $3/2$。因为 $t+r\le 2m+B$，所以

$$
2^{2m-1}\le y_m\le 2^{t+r}\left(\frac34\right)^r\le 2^{2m+B}\left(\frac34\right)^r.
$$

每把三个 $2$ 换成较小的因子，乘积就会降到原来的一半以下，因为 $(3/4)^3<1/2$。故 $r\le 3(B+1)$。在无穷多个下标中，可以选出无穷多个，使 $r$ 相同。

**第三步：两边的单调性矛盾。** 记 $h=2m+B-t\ge0$，其余 $r$ 个因子的分母依次是 $k_1,\ldots,k_r$。将短分解除以 $2^{2m}$，得到

$$
1-2^{-m}+4^{-m}=2^B\,2^{-h}\prod_{j=1}^r\left(1+\frac1{k_j}\right).
$$

任意无穷自然数列都含有无穷非降子列：先取全列最小值所在的一项，再到该项之后的尾列中取最小值，依次继续。对 $h,k_1,\ldots,k_r$ 逐个取这样的子列。只有有限个坐标，因此最终仍有无穷多项，且每个坐标都不下降。于是右边不增加。

然而左边从 $m$ 到 $m+1$ 的增量是 $(2^{m+1}-3)/4^{m+1}$，对 $m\ge1$ 严格为正。矛盾！因此

$$
\boxed{f(x_m)+f(y_m)-f(x_my_m)\longrightarrow+\infty.}
$$

证明排除了**所有**过短的分解，而非只分析某种算法。它没有给出超过指定节省量所需的具体 $m$，也没有断言节省量等于 $m$。

## 如何复核

在项目根目录使用 Lean 4.24.0 和 Lake 运行，无需 Mathlib：

```sh
lake build
lake env lean Audit.lean
```

1. [Rational.lean](ProductGap/Rational.lean) 的 `fractionProduct` 直接按正分母计算有理数乘积。`minLength_spec` 同时证明最短分解存在、其他分解都不会更短。
2. [Factors.lean](ProductGap/Factors.lean) 的 `descending_pair` 证明：如果因子数量有统一上界，那么任何无穷列乘积中都能找到后一项不大于前一项的一对。代码对长度上界作归纳，不必先固定 $r$。
3. [Compression.lean](ProductGap/Compression.lean) 的 `residual_bound` 对应第二步；`rising_cost` 把第三步推广到任意满足条件的归一化数列。
4. [ProductGap.lean](ProductGap.lean) 的 `savings_diverges` 给出整族的结论，`unbounded_savings` 回答原题。`unbounded_savings_rat` 不依赖题面中对“最短”的任何约定，直接比较一组合并分解与所有分别分解。

[Audit.lean](Audit.lean) 会列出定理和公理依赖。除了 `propext`、`Classical.choice`、`Quot.sound`，任何其他公理依赖都会使复核失败。

## 出处与贡献边界

2018 年 4 月 22 日，user133281 在 [MathOverflow 第 298441 题](https://mathoverflow.net/q/298441) 提出有界性问题。它比 2018 年 EGMO 第 2 题要求的“无穷多次严格不等”更强。此前的[交叉帖](https://math.stackexchange.com/q/2732868)里，[Ross Millikan](https://math.stackexchange.com/a/2732934) 提出了奇次幂分解的想法，[mjqxxxx](https://math.stackexchange.com/a/2748843) 讨论了计算结果和证明下界的困难。这里采用三次幂情形，用非降子列论证补上下界。原帖中 Lucia 关于单个整数对数估计的评论，也应与双变量问题区分开来。

本项目的论证和 Lean 代码使用了 AI 辅助。机器检查验证的是形式化命题和证明，不判定学术首创性，也不代表已经同行评审。

# Unbounded savings in products of consecutive ratios

[中文证明](README.zh-CN.md) · [Main theorems](ProductGap.lean) · [Axiom audit](Audit.lean)

**Answer to [MathOverflow 298441](https://mathoverflow.net/q/298441): the savings are unbounded.**

Let $f(n)$ be the least number of factors of the form $(k+1)/k$, with $k$ a positive integer, whose product is $n$. Repetitions are allowed. The telescoping product from $k=1$ to $n-1$ shows that a representation exists. Concatenation gives $f(xy)\le f(x)+f(y)$. Can the difference be arbitrarily large?

For every positive integer $m$, put

$$
x_m=2^m+1,\qquad y_m=2^{2m}-2^m+1.
$$

The theorem proved here is stronger than unboundedness:

$$
f(x_m)+f(y_m)-f(x_my_m)\longrightarrow+\infty.
$$

In other words, for each nonnegative integer $B$, **every sufficiently large** $m$ saves more than $B$ factors. The proof does not give a numerical threshold or an exact formula for $f(y_m)$.

## Proof

**1. Two exact lengths.** Every factor is at most $2$, so $2^a+1$ needs at least $a+1$ factors. Take $a$ copies of $2$ and the single ratio $(2^a+1)/2^a$ to attain this bound. Since $x_my_m=2^{3m}+1$, the savings are exactly $f(y_m)-2m$.

**2. Only a bounded number of factors can differ from two in a short product.** Suppose that for some fixed integer $B\ge0$, infinitely many $m$ admit a representation of $y_m$ with at most $2m+B$ factors. Choose one for each such $m$. Write $t$ for the number of twos and $r$ for the number of other factors. The latter are at most $3/2$. Hence

$$
2^{2m-1}\le y_m\le 2^{t+r}(3/4)^r\le 2^{2m+B}(3/4)^r.
$$

As $(3/4)^3<1/2$, we have $r\le 3(B+1)$. Pass to an infinite subsequence with $r$ constant. Write $h=2m+B-t\ge0$ and let $k_1,\ldots,k_r$ be the remaining denominators. Then

$$
\frac{y_m}{2^{2m}}=2^B\,2^{-h}\prod_{j=1}^r\left(1+\frac{1}{k_j}\right).
$$

**3. The two sides move in opposite directions.** Every infinite sequence of natural numbers has an infinite nondecreasing subsequence: choose a minimum of the current tail, then continue after its index. Apply this successively to $h,k_1,\ldots,k_r$. On the resulting infinite subsequence the right side is nonincreasing. But the left side is $1-2^{-m}+4^{-m}$, whose next-term increment is $(2^{m+1}-3)/4^{m+1}>0$ for $m\ge1$. This contradiction proves the claim.

## Check the Lean proof

Lean **4.24.0** is pinned in `lean-toolchain`. Only the bundled Lean and Std libraries are needed. With Lean and Lake available, run in the repository root:

```sh
lake build
lake env lean Audit.lean
```

The audit prints the statements and rejects any axiom dependency outside `propext`, `Classical.choice`, and `Quot.sound`. The GitHub workflow runs the build and the audit. No brute-force search or external mathematical oracle is required.

| Where to look | What is proved |
| --- | --- |
| [Order](ProductGap/Order.lean) | Existence of a minimum and selection of nondecreasing subsequences. |
| [Factors](ProductGap/Factors.lean) | Existence and optimality of a shortest word; exact length for $2^a+1$; a bounded-length product sequence has a nonincreasing pair. |
| [Compression](ProductGap/Compression.lean) | The cubic bound on non-two factors and the general `rising_cost` theorem. |
| [Rational](ProductGap/Rational.lean) | `minLength_spec` identifies the integer encoding with the minimum over actual rational products with positive denominators. |
| [Main file](ProductGap.lean) | `savings_diverges`, `unbounded_savings`, and `unbounded_savings_rat`. The last statement compares a single joint product directly with **all** separate representations, without mentioning the minimum function. |

Internally an offset $d\ge0$ represents $(d+2)/(d+1)$. The proof compares products by cross multiplication. It uses a bounded-length induction instead of fixing $r$ by pigeonhole as in the exposition.

## Sources and scope

- [user133281, MathOverflow 298441](https://mathoverflow.net/q/298441), April 22, 2018, and the [earlier Mathematics Stack Exchange discussion](https://math.stackexchange.com/q/2732868). This asks for a uniform bound, not just strict inequality infinitely often as in EGMO 2018, Problem 2.
- [Ross Millikan](https://math.stackexchange.com/a/2732934) suggested the odd-exponent factorization family. We use the cubic case. The missing step was to rule out substantially shorter representations of the second factor; an upper bound based on binary digits cannot do that.
- [mjqxxxx](https://math.stackexchange.com/a/2748843) discussed the lower-bound obstacle and computational examples. Lucia's comment on MathOverflow distinguished the logarithmic estimate for one integer from the two-variable question.

The argument and Lean formalization were developed with AI assistance. This repository presents a checkable proof, not a claim of publication priority or peer review.

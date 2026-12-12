# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Erdős–Hajnal conjecture on the logarithmic gap for set mappings

## Original statement

    For each positive integer $n$, fix an $n$-element set $X$. A set mapping assigns to every proper subset $A\subsetneq X$ a point $f(A)\in X\setminus A$. Let $H(n)$ be the least nonnegative integer $h$ for which there is a single such map $f$ satisfying
    
    $$\{f(A):A\subseteq Y,\ A\subsetneq X\}=X$$
    
    for every $Y\subseteq X$ with $|Y|\ge h$. Erdős and Hajnal conjectured that
    
    $$\lim_{n\to\infty}\bigl(H(n)-\log_2 n\bigr)=+\infty$$
    
    Does this limit hold?

## Source or original work

    Paul Erdős and András Hajnal, On a combinatorial problem, Matematikai Lapok 19 (1968), pp. 345–348. The definition is on p. 345 and the conjecture opens p. 346. The English summary is on p. 348. Cataloged as Erdős Problem 624.

## Definitions and assumptions

    The ground set is finite and nonempty, and $n$ tends to infinity through the positive integers. The set $Y$ may equal $X$. The whole ground set is excluded from the inputs of $f$. For each $y\in X$, the covering condition asks for some $A\subseteq Y$ with $A\subsetneq X$ and $f(A)=y$. The logarithm has base two and the difference is real-valued.

## Source attribution

Authors: Paul Erdős, András Hajnal

Location: On a combinatorial problem (1968), printed p. 345, threshold definition, and p. 346, first sentence. The English summary is on p. 348. / 《一个组合问题》（1968 年），第 345 页阈值定义、第 346 页首句及第 348 页英文摘要。

Paul Erdős and András Hajnal posed the conjecture and proved logarithmic bounds. Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer disproved the conjecture and formalized the disproof for both conventions. Ying Chen independently formalized a disproof of the unrestricted version. / Paul Erdős 和 András Hajnal 提出猜想并证明对数尺度的界。Will Howe、Grant Huffman、Jensen Kohlmeyer 与 Liam Kruer 否证猜想，并形式化了两种约定下的否证。Ying Chen 独立形式化了不限制映射值的版本的否证。

Previous manuscript commit: `94b1345c96179935a5e8b27a45e5c12d9fa1e0bd`

## 中文题名

Erdős–Hajnal 集合映射阈值与二进制对数之差的猜想

## 中文题面

对每个正整数 $n$，取一个含 $n$ 个元素的集合 $X$。集合映射 $f$ 给每个真子集 $A\subsetneq X$ 指定一个点 $f(A)\in X\setminus A$。令 $H(n)$ 为满足下述条件的最小非负整数 $h$。存在同一个这样的映射 $f$，使每个满足 $|Y|\ge h$ 的 $Y\subseteq X$ 都有

$$\{f(A):A\subseteq Y,\ A\subsetneq X\}=X$$

Erdős 和 Hajnal 猜想

$$\lim_{n\to\infty}\bigl(H(n)-\log_2 n\bigr)=+\infty$$

这个极限断言是否成立？

## 中文假设

底集有限且非空，$n$ 沿正整数趋于无穷。$Y$ 可以等于 $X$。映射 $f$ 的输入是真子集。覆盖条件要求每个 $y\in X$ 都有见证 $A\subseteq Y$，其中 $A\subsetneq X$ 且 $f(A)=y$。对数的底为二，差在实数中计算。

## 中文来源说明

Paul Erdős 与 András Hajnal，《一个组合问题》，Matematikai Lapok 第 19 卷（1968 年），第 345–348 页。定义见第 345 页，猜想见第 346 页开头，英文摘要见第 348 页。Erdős 问题目录列为第 624 题。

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

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gravgaard–Lee Conjecture 2.7 on Continued-Fraction Sumsets Modulo One

## Original statement

    For each positive integer $k$, let $F_{\le 2k}$ consist of the values of infinite regular continued fractions with all partial quotients between $1$ and $2k$, inclusive. Let $F_{\ge k}$ consist of $0$ and the values of all finite or infinite regular continued fractions with every partial quotient at least $k$.
    
    Is it true that for every positive integer $k$,
    $$
    F_{\le 2k}+F_{\ge k}\equiv\mathbb{R}\pmod 1?
    $$
    Equivalently, for every $k\ge 1$ and every $r\in\mathbb{R}$, must there exist $x\in F_{\le 2k}$, $y\in F_{\ge k}$, and $m\in\mathbb{Z}$ with $x+y=r+m$?

## Source or original work

    Maiken Gravgaard and Ying Wai Lee, Decomposition of real numbers into sums of Lüroth sets, arXiv:2506.12513v2, 17 February 2026. Section 2.1, Conjecture 2.7, p. 8. Definitions in Sections 1 and 1.1, pp. 1–3.

## Definitions and assumptions

    The continued fractions have integer part zero and positive integer partial quotients. Finite values use the conventions
    $$
    [\,]=0,\qquad [a_1,\ldots,a_n]=\frac{1}{a_1+[a_2,\ldots,a_n]}\quad(n\ge 1).
    $$
    The value of an infinite continued fraction is the limit of its finite truncations. The sum of two sets denotes their Minkowski sum. The relation $A\equiv B\pmod 1$ means $A+\mathbb{Z}=B+\mathbb{Z}$.

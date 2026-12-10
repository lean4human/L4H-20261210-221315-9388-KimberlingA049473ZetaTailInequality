# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling’s zeta tail conjecture for OEIS A049473

## Original statement

    Let $a(n)$ be the nearest integer to $n/\sqrt{2}$, the term at index $n$ of OEIS A049473. For every integer $m\ge 0$, define
    $$
    s(m)=\zeta(3)-\sum_{k=1}^{m}\frac{1}{k^3}.
    $$
    
    Does the following hold for every integer $n\ge 1$?
    $$
    s(a(n))<\frac{1}{n^2}<s(a(n)-1)
    $$

## Source or original work

    Clark Kimberling, 5 October 2014 comment on The On-Line Encyclopedia of Integer Sequences, A049473, COMMENTS, second comment, first clause of the conjecture.

## Definitions and assumptions

    The sequence is indexed from $0$. The sum for $m=0$ is empty and equals $0$. The symbol $\zeta$ denotes the Riemann zeta function.

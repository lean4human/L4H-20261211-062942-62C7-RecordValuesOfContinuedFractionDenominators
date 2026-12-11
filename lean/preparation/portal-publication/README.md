# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    McEachen’s conjecture on the record values of OEIS A372763

## Original statement

    An index $n\ge 3$ gives a record if $a(j)<a(n)$ for every integer $j$ with $3\le j<n$. McEachen conjectured that the record values, in order of occurrence, are exactly the terms of OEIS A045375 with index $m>2$. This tail consists of the primes greater than $7$ that are congruent to $1$ modulo $6$. The conjecture asserts the following equivalence.
    
    $$
    \forall r\in\mathbb{N},\quad
    \bigl(\exists n\in\mathbb{N},\ n\ge 3\ \land\ a(n)=r\ \land\
      \forall j\in\mathbb{N},\ (3\le j<n\implies a(j)<r)\bigr)
    \iff
    \bigl(r>7\ \land\ r\text{ is prime}\ \land\ r\equiv 1\pmod{6}\bigr).
    $$

## Source or original work

    Bill McEachen’s comment of August 3, 2024, in the Comments section of OEIS entry A372763, authored by Mohammed Bouras.

## Definitions and assumptions

    For each integer $n\ge 3$, define the rational numbers $t_{n,k}$ by working backward from $k=n$.
    
    $$
    t_{n,n}=n+5,\qquad
    t_{n,k}=k-\frac{k+1}{t_{n,k+1}}\quad(k=n-1,n-2,\ldots,2).
    $$
    
    Let $a(n)$ be the positive denominator of $1/t_{n,2}$ in lowest terms. This defines OEIS A372763.

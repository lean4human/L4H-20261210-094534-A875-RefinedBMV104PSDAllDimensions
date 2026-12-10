# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The refined Bessis–Moussa–Villani product lower bound at (10,4) in all finite dimensions

## Original statement

    Let $d$ be any finite dimension and let $A,B\in M_d(\mathbb C)$ be positive semidefinite. Let $\mathcal W_{10,4}$ be the set of the $\binom{14}{4}=1001$ ordered words containing ten letters $A$ and four letters $B$. For $w\in\mathcal W_{10,4}$, write $w(A,B)$ for the matrix product in the order specified by $w$. Does the following inequality hold for every such pair?
    
    $$
    \frac{1}{1001}\sum_{w\in\mathcal W_{10,4}}\operatorname{Re}\operatorname{Tr}\bigl(w(A,B)\bigr)
    \ge \operatorname{Re}\operatorname{Tr}\bigl((A^{5/2}B)^4\bigr)?
    $$
    
    Here $\operatorname{Tr}$ is the ordinary, unnormalized matrix trace. The spectral power $A^{5/2}$ raises each eigenvalue to the power $5/2$, with $0^{5/2}=0$.

## Source or original work

    Daniel Hägele, On the lower bound of the refined Bessis–Moussa–Villani conjecture: proof of the cases S₆,₃ and S₇,₃ for 3 × 3 matrices, arXiv:2611.00129v1 (29 October 2026), DOI 10.48550/arXiv.2611.00129. PDF p. 2, §1, the product comparison (Eₙ,ₘ) at (n,m) = (10,4) and the proved ranges in Theorem 2. PDF p. 3, Lemma 2 relates (Eₙ,ₘ) to the exponential lower bound.

## Definitions and assumptions

    The two matrices have the same finite size and may be singular. The Lean quantifier includes the zero-dimensional case, where both sides vanish.

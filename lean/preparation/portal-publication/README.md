# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum subgroup conjugacy ratios for groups of prime-power order

## Original statement

    For every prime $p$ and every integer $n\ge 3$, determine the two minimum values
    $$
    \min_{\substack{G\text{ finite}\\ |G|=p^n}} d'(G)
    \qquad\text{and}\qquad
    \min_{\substack{G\text{ finite}\\ |G|=p^n}} d^*(G).
    $$

## Source or original work

    Mihai-Silviu Lazorec and Marius Tărnăuceanu, On the number of conjugacy classes of subgroups of a finite group, arXiv version two. Section Four, Problem Four dot Three, second displayed question, page thirteen.

## Definitions and assumptions

    For a finite group $G$, let $L(G)$ be the full subgroup lattice, including the trivial subgroup and $G$ itself, and let $k'(G)$ be the number of conjugacy classes of subgroups under conjugation by elements of $G$. Define
    $$
    d'(G)=\frac{k'(G)}{|L(G)|},
    \qquad
    d^*(G)=\min\{d'(H/N)\mid H\le G,\ N\trianglelefteq H\}.
    $$
    Thus the sections of $G$ in the definition of $d^*$ are all quotients of subgroups by their normal subgroups.

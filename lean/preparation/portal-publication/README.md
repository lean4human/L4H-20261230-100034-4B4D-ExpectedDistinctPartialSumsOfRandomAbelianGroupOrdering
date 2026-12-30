# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Expected number of distinct partial sums of a random ordering of a finite abelian group

## Original statement

    Let $G$ be a finite abelian group of order $n$, let $x_1,\dots,x_n$ be a uniformly random ordering of its elements and put $S_t=x_1+\dots+x_t$. Let $N$ be the number of distinct elements among $S_1,\dots,S_n$. Then for every $\varepsilon>0$ there is a constant $C_\varepsilon$, independent of the group, such that $\left|\mathbb{E}N-(1-e^{-1})n\right|\le C_\varepsilon n^{\varepsilon}$. Moreover there are absolute constants $K$ and $n_0$ such that $\left|\mathbb{E}N-(1-e^{-1})n\right|\le\exp\left(K\log n/\log\log n\right)$ whenever $n\ge n_0$.

## Source or original work

    Weiming Kong states this as Theorem 1 of a 2026 arXiv preprint on Lev's conjecture and proves it in Section 3. Vsevolod F. Lev proposed the leading asymptotic in a paper published in 2006, and Berend, Mamana and Robinson restated it together with their linear bounds.

## Definitions and assumptions

    The ordering is uniform over all $n!$ bijections from the positions $1,\dots,n$ to the group. The empty sum $S_0$ is not counted and the full sum $S_n$ is counted. The constants do not depend on the isomorphism type of the group. Logarithms are natural.

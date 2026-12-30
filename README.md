# Expected number of distinct partial sums of a random ordering of a finite abelian group

## Original statement

Let $G$ be a finite abelian group of order $n$, let $x_1,\dots,x_n$ be a uniformly random ordering of its elements and put $S_t=x_1+\dots+x_t$. Let $N$ be the number of distinct elements among $S_1,\dots,S_n$. Then for every $\varepsilon>0$ there is a constant $C_\varepsilon$, independent of the group, such that $\left|\mathbb{E}N-(1-e^{-1})n\right|\le C_\varepsilon n^{\varepsilon}$. Moreover there are absolute constants $K$ and $n_0$ such that $\left|\mathbb{E}N-(1-e^{-1})n\right|\le\exp\left(K\log n/\log\log n\right)$ whenever $n\ge n_0$.

## Source or original work

Weiming Kong states this as Theorem 1 of a 2026 arXiv preprint on Lev's conjecture and proves it in Section 3. Vsevolod F. Lev proposed the leading asymptotic in a paper published in 2006, and Berend, Mamana and Robinson restated it together with their linear bounds.

## Definitions and assumptions

The ordering is uniform over all $n!$ bijections from the positions $1,\dots,n$ to the group. The empty sum $S_0$ is not counted and the full sum $S_n$ is counted. The constants do not depend on the isomorphism type of the group. Logarithms are natural.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On Lev's conjecture on random partial sums in finite abelian groups

https://arxiv.org/pdf/2612.33544v1

Paper 6b335e97735b7ec69de28586 / 13 / root

SHA-256: 30f7a7a938ab5f87a97e87a5f21339713e4330844a0919084c99f50be8e5bac9

Section 1 Introduction, page 1, Theorem 1 (Expectation)

Let $x_1, \dots, x_n$ be a uniformly random ordering of the elements of a finite abelian group $G$ of order $n$. Define $S_t = \sum_{i=1}^{t} x_i$ and $N = |\{S_1, \dots, S_n\}|$. The final sum $S_n = \sum_{g \in G} g$ is deterministic, and the initial sum $S_0$ is not counted. Lev asked whether $$\mathbb{E}N = (1 - e^{-1} + o(1))n$$ as $n \to \infty$ [1]; the conjecture is restated in equation (1.1) of Berend, Mamana and Robinson [2]. Their Theorem 2.1 gives lower and upper leading constants $1/2$ and $(1 + \log 2)/2$, respectively. We prove the conjecture uniformly, with a quantitative error. Theorem 1 (Expectation). For every fixed $\varepsilon > 0$, $$\mathbb{E}N = (1 - e^{-1})n + O_\varepsilon(n^\varepsilon),$$ uniformly over finite abelian groups of order $n$. More precisely, for sufficiently large $n$ the error is bounded by $\exp(O(\log n/\log\log n))$.

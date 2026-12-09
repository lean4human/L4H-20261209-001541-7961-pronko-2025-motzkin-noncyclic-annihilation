# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pronko’s annihilation conjecture for nontrivial translation eigenstates of the periodic Motzkin chain

## Original statement

    For each $N\ge 2$, consider the periodic spin-$1$ Motzkin chain on $(\mathbb C^3)^{\otimes N}$ with ordered site basis $(u,f,d)$. Use the local spin matrices and the global operators
    $$
    s^+=\begin{pmatrix}0&1&0\\0&0&1\\0&0&0\end{pmatrix},
    \qquad s^-=(s^+)^{\mathsf T},\qquad
    \Sigma^\pm=\sum_{\substack{r\in\{-2,-1,0,1,2\}^N\\ \sum_i r_i=\pm1}}
    s^{r_1}\otimes\cdots\otimes s^{r_N}.
    $$
    Here $s^0=I$, $s^{\pm1}=s^\pm$, and $s^{\pm2}=(s^\pm)^2$. The local projector and periodic Hamiltonian are
    $$
    \Pi=\frac12\sum_{w\in\{|uf\rangle-|fu\rangle,\ |df\rangle-|fd\rangle,\ |ud\rangle-|ff\rangle\}} |w\rangle\langle w|,
    \qquad H_N=\sum_{j=1}^N\Pi_{j,j+1}.
    $$
    In $\Pi_{j,j+1}$, the first factor acts on site $j$ and the second on site $j+1$, with indices taken modulo $N$. The one-site translation $C_N$ acts by $C_N|a_1,\ldots,a_N\rangle=|a_N,a_1,\ldots,a_{N-1}\rangle$. Prove or disprove that every nonzero common eigenvector $\psi$ of $H_N$ and $C_N$ with translation eigenvalue $c\ne1$ satisfies
    $$
    \Sigma^+\psi=0,\qquad \Sigma^-\psi=0.
    $$

## Source or original work

    Andrei G. Pronko, Symmetries of the periodic Fredkin chain, arXiv:2507.18291v2 (30 September 2025). §5, paragraph beginning “Conjecture 1 can also be formulated”, printed p. 12. See §3.1, Conjecture 1, p. 7, for the eigenstate condition and §2.1, pp. 3–4, for the action of translation. The model and operators come from the paper cited as [25].

## Definitions and assumptions

    $N\ge2$. The vector $\psi$ is nonzero and $H_N\psi=E\psi$, $C_N\psi=c\psi$ for scalars $E,c\in\mathbb C$ with $c\ne1$.

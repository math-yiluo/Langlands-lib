# The local trace formula for the Levi data of split SL₂

Source: James Arthur, *A stable trace formula III. Proof of the main
theorems*, Ann. of Math. 158 (2003) (`arthur-stable-trace-formula-III`,
SHA-256 `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`),
§6, pp. 74–77: the expansions (6.1)–(6.4) and Proposition 6.1.

The module `Invariant` states the expansions (6.1)–(6.4) over a
`LeviSystem`, with sums over all Levi subgroups $M\subseteq L$ and
coefficients $c(L,M)=|W_0^M|\,|W_0^L|^{-1}(-1)^{\dim(A_M/A_L)}$ (`Tests.coeff`).
This file writes them out for a group with two semistandard Levi subgroups,
the diagonal torus $T$ and $G$ itself, as for split $SL_2$. Then
$|W_0^T|=1$, $|W_0^G|=2$, $\dim A_T=1$ and $\dim A_G=0$ (the centre of
$SL_2$ is finite), so the only proper coefficient is $c(G,T)=-\tfrac12$.

The file does not construct the Levi system of $SL_2$. It works with any
`LeviSystem` and `Tests D` satisfying the hypotheses `SLTwoShape D T` below,
which list the properties of these Levi data that the computation uses. A
`LeviSystem` describes one connected reductive group, so the file concerns
the case of a single connected group, not that of a $K$-group with several
components. The same hypotheses hold for the Levi data of split $PGL_2$,
whose centre is trivial.

## The hypotheses

`SLTwoShape D T` (a `Prop`-valued structure, for `D : Tests S` and
`T : S.Levi`) asks that

- `ne_ambient`: $T\neq G$, where $G$ is `S.ambient`;
- `eq_or_eq`: every Levi subgroup of the system is $T$ or $G$;
- `weylOrder_torus`, `weylOrder_ambient`: $|W_0^T|=1$ and $|W_0^G|=2$;
- `rank_torus`, `rank_ambient`: `D.rank T = 1` and `D.rank S.ambient = 0`,
  that is $\dim\mathfrak a_T=1$ and $\dim\mathfrak a_G=0$.

From these, `lt_ambient` ($T<G$), `not_lt_torus` (no Levi subgroup is
properly contained in $T$) and `univ_eq` (the Levi subgroups form the set
$\{T,G\}$) follow, and `coeff_torus` computes
$c(G,T)=\tfrac12\cdot(-1)^{1+0}=-\tfrac12$.

## The invariant distributions

Write $\phi_T(f)$ for the test `D.lift S.ambient T lt_ambient f` on
$T(F)\times T(F)$, which stands for a test with invariant image
$\phi^G_T(f)$.

- `invariant_torus`: $I^T(f)=J^T(f)$, since $T$ has no proper Levi subgroup.
- `invariant_ambient`: $I^G(f)=J^G(f)+\tfrac12 J^T(\phi_T(f))$. This is the
  recursion $J^G(f)=I^G(f)+c(G,T)\,I^T(\phi_T(f))$ of STF III p. 76 with
  $c(G,T)=-\tfrac12$ and $I^T=J^T$.

## Geometric side

For `G : Geometric D`, with the weighted orbital integrals
$J^L_M(\gamma,f)$ (`G.orbital L M γ f`) and the measures $d\gamma$
(`G.μ M`):

- `invariantOrbital_ambient`: $I^G_G(\gamma,f)=J^G_G(\gamma,f)$.
- `invariantOrbital_torus`:
  $I^G_T(\gamma,f)=J^G_T(\gamma,f)-J^T_T(\gamma,\phi_T(f))$, the relation
  $J^G_T(\gamma,f)=I^G_T(\gamma,f)+I^T_T(\gamma,\phi_T(f))$ solved for
  $I^G_T$, with $I^T_T=J^T_T$.
- `side_ambient`: the right side of (6.3) for $G$ is
  $$\int J^G_G(\gamma,f)\,d\gamma-\tfrac12\int J^G_T(\gamma,f)\,d\gamma,$$
  the first integral over the classes of $G$ and the second over those of
  $T$.
- `invariantSide_ambient`: the right side of (6.1) for $G$ is
  $\int J^G_G(\gamma,f)\,d\gamma-\tfrac12\int I^G_T(\gamma,f)\,d\gamma$.
- `invariant_eq_geometric`: given (6.3) for every Levi subgroup
  (`Geometric.Expansion`) and the integrability of the invariant orbital
  integrals (`Geometric.Integrable`), (6.1) for $G$ reads
  $$I^G(f)=\int J^G_G(\gamma,f)\,d\gamma-\tfrac12\int
  \bigl(J^G_T(\gamma,f)-J^T_T(\gamma,\phi_T(f))\bigr)\,d\gamma.$$
  It is `Geometric.invariant_eq_invariantSide` combined with the two
  previous items.

## Spectral side

For `P : Spectral D`, with the function $i^M(\tau)$ (`P.index M τ`), the
weighted characters $J^L_M(\tau,f)$ (`P.character L M f τ`), the characters
$f_M(\tau)$ (`P.trace M f τ`) and the measures $d\tau$ (`P.μ M`):

- `spectral_side_ambient`: the right side of (6.4) for $G$ is
  $$\int i^G(\tau)J^G_G(\tau,f)\,d\tau-\tfrac12\int
  i^T(\tau)J^G_T(\tau,f)\,d\tau.$$

## Both sides

- `local_trace_formula`: given (6.3) and (6.4) for every Levi subgroup
  (`Geometric.Expansion`, `Spectral.Expansion`), both are equal to $J^G(f)$,
  so
  $$\int J^G_G(\gamma,f)\,d\gamma-\tfrac12\int J^G_T(\gamma,f)\,d\gamma
  =\int i^G(\tau)J^G_G(\tau,f)\,d\tau-\tfrac12\int
  i^T(\tau)J^G_T(\tau,f)\,d\tau.$$
- `invariant_local_trace_formula`: given in addition the integrability
  hypothesis and the canonical normalization of the weighted characters
  (`Spectral.Canonical`), (6.1) = (6.2) for $G$ reads
  $$\int J^G_G(\gamma,f)\,d\gamma-\tfrac12\int
  \bigl(J^G_T(\gamma,f)-J^T_T(\gamma,\phi_T(f))\bigr)\,d\gamma
  =\int i^G(\tau)f_G(\tau)\,d\tau.$$
  Both sides equal $I^G(f)$, by `invariant_eq_geometric` and
  `Spectral.invariant_eq_discrete`.

## Proofs

Each sum over Levi subgroups is rewritten with `univ_eq` and
`Finset.sum_pair` as the sum of its terms at $T$ and at $G$; the conditions
$T<G$, $\neg\,G<G$, $T\le G$ and $G\le G$ select the terms, `coeff_torus` and
`Tests.coeff_self` give the coefficients, and `ring` or `simp` finishes. In
`invariantOrbital_ambient` the proper term, `invariantAt` for $M=G$ evaluated
at $L=T$, vanishes by `Tests.invariantAt_of_not_le`, since $G\not\le T$.
The file proves all its statements and adds no hypotheses beyond those
named above.

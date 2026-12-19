# Proof of the multiplicity formula for the identity twist

Module `Langlands.TraceFormula.TwistedDiscrete.IdentityTwistProof`, namespace
`Langlands.TraceFormula.TwistedDiscrete`.

`identityTwist` proves `IdentityTwistStatement` (module
`Langlands.TraceFormula.TwistedDiscrete.TraceStatement`, whose
[page](TraceStatement.md) describes its data and hypotheses) at its full universes, with no
added hypothesis. It is derived from `fixedIsotypicTrace` (module
`Langlands.TraceFormula.TwistedDiscrete.FixedIsotypicTraceProof`, see its
[page](FixedIsotypicTraceProof.md)), the proof of `FixedIsotypicTraceStatement`.

The setting is a norm-preserving representation $\rho$ of a group $G$ on a complex Hilbert
space $H$, an irreducible subrepresentation $P$ with a unit vector $w_0$
(`PointedIrreducible ρ`) and its multiplicity space $M$ (`multiplicity hρ P`), the values
$T(w_0)$ of the bounded intertwiners $T:P\to H$. The module specializes the twist to the
identity, $\theta=\mathrm{id}$, $\omega=1$, $U=\mathrm{id}_H$ and $A=\mathrm{id}_P$. This is
the untwisted multiplicity formula behind the spectral side of the ordinary trace formula,
the case $\theta=1$, $\omega=1$ of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.5.1, printed pp. 1203–1206.

## Statement

- `identityTwist : IdentityTwistStatement.{uG, uH}`.

  For a norm-preserving representation `ρ` of `G` on a complex Hilbert space `H`: the
  identity of `H` is a twist for `θ = MulEquiv.refl G` and `ω = 1`; and for every
  `P : PointedIrreducible ρ`, the identity of `P.space` is a twisted self-intertwiner, the
  operator `twistedMultiplicityOperator hρ hU P (LinearIsometryEquiv.refl ℂ P.space) hA`
  that these identities induce on `M = multiplicity hρ P` is `ContinuousLinearMap.id ℂ M`,
  with operator trace `Module.finrank ℂ M` when `M` is finite-dimensional; and for every `X`
  with `IsInBicommutant ρ X` whose compression to `E = isotypicPart ρ hρ P.space` is trace
  class,

  ```
  operatorTrace (summandCompression (isotypicPart ρ hρ P.space) X) =
    operatorTrace (summandCompression P.space X) * Module.finrank ℂ (multiplicity hρ P)
  ```

## Declarations

- `operatorTrace_id_eq_finrank M`: for a complex Hilbert space $M$,
  `operatorTrace (ContinuousLinearMap.id ℂ M) = Module.finrank ℂ M`. When $M$ is
  infinite-dimensional both sides are $0$.
- `twistCovariant_refl ρ`: `TwistCovariant ρ (MulEquiv.refl G) 1 (LinearIsometryEquiv.refl ℂ H)`,
  that is $\rho(g)x=1\cdot\rho(g)x$.
- `isTwistedSelfIntertwiner_refl ρ W`: the identity of any subspace $W$ is a twisted
  self-intertwiner for $\theta=\mathrm{id}$ and $\omega=1$.
- `twistedMultiplicityOperator_refl hρ hU P hA`: the operator that the identity twist
  and $A=\mathrm{id}_P$ induce on $M$ is `ContinuousLinearMap.id ℂ (multiplicity hρ P)`.
- `identityTwistStatement_of_fixedIsotypicTrace`:
  `FixedIsotypicTraceStatement.{uG, uH} → IdentityTwistStatement.{uG, uH}`.
- `identityTwist : IdentityTwistStatement.{uG, uH}`, which is
  `identityTwistStatement_of_fixedIsotypicTrace fixedIsotypicTrace`.

## Proof

**The trace of the identity.** If $M$ is finite-dimensional,
`operatorTrace_eq_linearMap_trace` (module
`Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace`) turns the operator trace into
the linear-algebra trace, and `LinearMap.trace_id` gives the dimension. Otherwise
`Module.finrank` is $0$ (`Module.finrank_of_not_finite`). The operator trace
`operatorTrace` is by definition the sum `∑'` of the diagonal coefficients
$\langle b_i, b_i\rangle$ in a Hilbert basis $b$ chosen once for $M$. The index set of
$b$ is infinite: were it finite, `HilbertBasis.toOrthonormalBasis` would give a finite
basis of $M$. Each coefficient is $\|b_i\|^2=1$, and a nonzero constant is not summable
over an infinite index set (`summable_const_iff`), so the sum is $0$
(`tsum_eq_zero_of_not_summable`).

**The identity twist.** The covariance relations reduce to $\rho(g)x=\rho(g)x$ and to
$\rho(g)x=y$ for $y=\rho(g)x$, closed by `simp`.

**The operator on the multiplicity space.** By `twistedMultiplicityOperator_apply`, the
operator sends $m\in M$ to $U\bigl(T_m(A^{-1}w_0)\bigr)$, where $T_m$ is the intertwiner
with $T_m(w_0)=m$ (`L2Factorization.lift`). For $U$ and $A$ the identities this is
$T_m(w_0)=m$, which is `L2Factorization.lift_apply_w₀`.

**The reduction.** The first two parts of `IdentityTwistStatement` are
`twistCovariant_refl` and `isTwistedSelfIntertwiner_refl`. The multiplicity operator is
the identity by `twistedMultiplicityOperator_refl`, and its trace is
`Module.finrank ℂ (multiplicity hρ P)` by `operatorTrace_id_eq_finrank`; this holds
without assuming that the multiplicity space is finite-dimensional. For $X$ in the
bicommutant with $X_{E(P)}$ trace class, the operators $X\circ U'$ and
$X_P\circ A'$ are $X$ and $X_P$ (equal pointwise by definition). Hence
`FixedIsotypicTraceStatement`, applied to the identity twist and $A=\mathrm{id}_P$,
gives
$$\operatorname{tr}(X_{E(P)})=\operatorname{tr}(X_P)\cdot\operatorname{tr}(\mathrm{id}_M)
=\operatorname{tr}(X_P)\cdot\operatorname{finrank}(M).$$
Of its three conclusions only this trace identity is used. When $M$ is
infinite-dimensional the right side is $0$; the identity then says that the trace of
$X_{E(P)}$ vanishes, which `FixedIsotypicTraceStatement` supplies through the trace of
the identity.

**The theorem.** `identityTwist` applies `identityTwistStatement_of_fixedIsotypicTrace` to
`fixedIsotypicTrace`.

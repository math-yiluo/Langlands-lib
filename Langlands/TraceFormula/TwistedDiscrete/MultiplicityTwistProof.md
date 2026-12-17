# Proof of the twist on the multiplicity space

Module `Langlands.TraceFormula.TwistedDiscrete.MultiplicityTwistProof`, namespace
`Langlands.TraceFormula.TwistedDiscrete`.

`multiplicityTwist` proves `MultiplicityTwistStatement` (module
`Langlands.TraceFormula.TwistedDiscrete.TransportStatement`, whose page describes the setting) at
its full universes, with no added hypothesis.

## Statement

- `multiplicityTwist : MultiplicityTwistStatement.{uG, uH}`.

  Let $\rho$ be a norm-preserving representation of a group $G$ on a complex Hilbert space $H$,
  $U$ a linear isometric equivalence of $H$ with `TwistCovariant ρ θ ω U`, that is
  $\rho(\theta g)\,U=\omega(g)\,U\,\rho(g)$, and $P$ a `PointedIrreducible ρ`: an irreducible
  subrepresentation `P.space` with a unit vector $w_0$ = `P.point`. Write $M$ = `multiplicity hρ P`
  and, for a twisted self-intertwiner $A$ of `P.space`, $B_A$ =
  `twistedMultiplicityOperator hρ hU P A hA`. Then

  1. $M\le$ `isotypicPart ρ hρ P.space`;
  2. $\|B_Am\|=\|m\|$ for every $m\in M$, and $B_A$ is surjective;
  3. for every twisted self-intertwiner $A'$ there is $c$ in the unit circle with $A'x=c\,Ax$ for
     all $x$ and $B_{A'}m=c^{-1}B_Am$ for all $m$.

## Proof

Throughout, the intertwiners are the elements of `L2Factorization.intertwiners` for the bounded
action `boundedAction ρ hρ`, target `⊤` and source `P.space`, and $T_m$ is the intertwiner
`lift … m` attached to $m\in M$. By definition of `twistedMultiplicityOperator`,
$B_Am=U\,T_m(A^{-1}w_0)$ (`twistedMultiplicityOperator_apply`).

- By [`norm_intertwiner_apply`](IntertwinerNorm.md), for an intertwiner $T$ and $v$ in `P.space`,
  $\|Tv\|=\|Tw_0\|\,\|v\|$. This is Schur orthogonality
  `L2Factorization.inner_intertwiners` with $S=T$ and $w'=w=v$:
  $\langle Tv,Tv\rangle=\langle Tw_0,Tw_0\rangle\langle v,v\rangle$, followed by taking square roots
  of nonnegative reals.

- `mem_isotypicPart_of_mem_multiplicity` (item 1): every point of $M$ lies in
  `isotypicPart ρ hρ P.space`. A point of $M$ is $Tw_0$ for an intertwiner $T$
  (`L2Factorization.mem_multiplicitySpace`). If $Tw_0=0$ it lies in every subspace. Otherwise
  $r=\|Tw_0\|>0$ and, by `norm_intertwiner_apply`, $V=r^{-1}T$ is a linear isometry
  `P.space → H` intertwining the restricted action with `boundedAction ρ hρ`. The lemmas of
  `Langlands.TraceFormula.L2Factorization.IrreducibleTransfer` show that its range $Q$ is nonzero
  (`range_linearIsometry_ne_bot`, using `P.space ≠ ⊥`), closed (`isClosed_range_linearIsometry`),
  invariant (`range_linearIsometry_invariant`) and without proper nonzero closed invariant
  subspaces (`range_linearIsometry_irreducible`), so `IsIrreducibleInvariantSubspace` holds for
  $Q$. The inverse of `linearIsometryRangeEquiv V` is a unitary equivalence $Q\to$ `P.space`
  intertwining the restricted actions, so $Q\in$ `equivalentIrreducibles (boundedAction ρ hρ)
  P.space`. Finally $Tw_0=V(r\,w_0)\in Q\le\sup(\text{equivalentIrreducibles})\le$ its closure,
  which is `isotypicPart ρ hρ P.space` by definition.

- `lift_apply_point`: $T_m(w_0)=m$. This is `L2Factorization.lift_apply_w₀`, restated with the
  point typed in `multiplicity hρ P` so that it rewrites the terms produced by
  `twistedMultiplicityOperator_apply`.

- `norm_twistedMultiplicityOperator` (item 2, isometry).
  $\|B_Am\|=\|T_m(A^{-1}w_0)\|=\|T_mw_0\|\,\|A^{-1}w_0\|=\|m\|$, since $U$ and $A^{-1}$ preserve
  norms, by `norm_intertwiner_apply`, `lift_apply_point` and $\|w_0\|=1$.

- `surjective_twistedMultiplicityOperator` (item 2, surjectivity). Given $m'\in M$, let
  $S=T_{m'}$ and $T=U^{-1}\circ S\circ A$. The proof checks directly that $T$ is an
  intertwiner. For $w$ in `P.space` and $r=\rho(g)w$: the twisted relation for $A$ gives
  $\rho(\theta g)(Aw)=\omega(g)\,Ar$; $S$ intertwines, so
  $\omega(g)\,S(Ar)=\rho(\theta g)\,S(Aw)$; the covariance of $U$ applied to $U^{-1}S(Aw)$ gives
  $\rho(\theta g)\,S(Aw)=\omega(g)\,U\rho(g)\,U^{-1}S(Aw)$. Cancelling the nonzero scalar
  $\omega(g)$ (`smul_right_injective`, `Circle.coe_ne_zero`) gives
  $T(\rho(g)w)=\rho(g)\,Tw$. The point $m=Tw_0$ of $M$ (`evalPoint`) has $T_m=T$
  (`L2Factorization.lift_eval`), so $B_Am=U\,U^{-1}S(A A^{-1}w_0)=Sw_0=m'$.

- `exists_circle_twistedMultiplicityOperator` (item 3). The operator $Z=A^{-1}A'$ on `P.space`
  commutes with the restricted action: for $r=\rho(g)x$ and $s=\rho(g)(A^{-1}A'x)$, the twisted
  relations for $A'$ and for $A$ give $\rho(\theta g)(A'x)=\omega(g)\,A'r$ and
  $\rho(\theta g)(A'x)=\omega(g)\,As$, so $A'r=As$ after cancelling $\omega(g)$, that is
  $Z(\rho(g)x)=\rho(g)Zx$. Schur's lemma for the irreducible unitary action on `P.space`
  (`L2Factorization.boundedIntertwiners_self_eq_smul`) gives $c\in\mathbb C$ with $Z=c\cdot\mathrm{id}$,
  hence $A'x=c\,Ax$ for all $x$. Evaluating norms at $w_0$ gives $|c|=1$, so $c$ defines an
  element of `Circle`. Then $A'^{-1}w_0=c^{-1}A^{-1}w_0$, because $A'(c^{-1}A^{-1}w_0)=w_0$, and
  by linearity of $T_m$ and $U$,
  $B_{A'}m=U\,T_m(c^{-1}A^{-1}w_0)=c^{-1}B_Am$.

- `multiplicityTwist` assembles the four lemmas.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Declarations, in order

- `mem_isotypicPart_of_mem_multiplicity`
- `lift_apply_point`
- `norm_twistedMultiplicityOperator`
- `surjective_twistedMultiplicityOperator`
- `exists_circle_twistedMultiplicityOperator`
- `multiplicityTwist`

## Literature

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
  Progress in Mathematics 317, Birkhäuser, 2016 (`moeglin-waldspurger-2016-twisted-stabilization-2`),
  X.5.1, printed p. 1204, defines the twisted operator $\rho_{\mathrm{disc}}(\gamma,\omega)$ and
  checks the relation $\rho_{\mathrm{disc}}(x\gamma y,\omega)=\omega(y)\rho(x)\rho_{\mathrm{disc}}(\gamma,\omega)\rho(y)$
  that `TwistCovariant` abstracts. The facts proved here (the multiplicity space lies in the
  isotypic part, the induced operator on it is unitary, and the normalized twisted intertwiner is
  unique up to a scalar of absolute value one) are standard facts on unitary representations,
  used in X.5.1 without being stated. The proof above follows the direct Hilbert space argument
  with Schur's lemma.

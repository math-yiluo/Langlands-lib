# The operator $M_{P|u.P}(0)\circ\gamma_\omega$ of a proper Levi term

Source: C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, printed pp. 1204–1205
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## Mathematical content

For a proper Levi subgroup $M$, $P\in\mathcal P(M)$ and a regular rational twisted
normalizer $u$ of $M$, the operator of the $(M,u)$ term of the $t$-discrete part is
$$\rho_{\mathrm{disc},M,u,\omega}(\gamma)=M_{P|u.P}(0)\circ\gamma_\omega,$$
where $\gamma_\omega$ is the pointwise operator `ProperLevi.transfer` of the module
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Pointwise`, from the discrete
automorphic forms on $M(F)U_P(\mathbb A)\backslash G(\mathbb A)$ to those on
$M(F)U_{u.P}(\mathbb A)\backslash G(\mathbb A)$, and $M_{P|u.P}(0)$ is the standard
intertwining operator at $\lambda=0$.

This module does not construct the completed spaces $H_P$, $H_{u.P}$ of discrete
automorphic forms nor the intertwining operator. They enter as data with explicit
properties, and the module derives the consequences used for the weighted traces.

## Definitions

- `IsTwistedTransfer ρP ρQ τ ω T`: for a linear isometric equivalence
  $T:H_P\to H_Q$, $\rho_Q(\tau g)\,T=\omega(g)\,T\,\rho_P(g)$ for all $g$.
- `IsIntertwiner ρQ ρP A`: $A\,\rho_Q(g)=\rho_P(g)\,A$ for all $g$.
- `Realization ρ Γ` (structure): a realization of a Hilbert representation on
  automorphic forms. Its fields: a dense $\rho$-invariant subspace `forms`, and an
  injective linear map `eval` from it to the left $\Gamma$-invariant functions
  `RationalPullback.Functions Γ`, carrying $\rho(g)$ to right translation
  (`equivariant`).
- `RealizesTransfer θ ω Γ hω d a RP RQ T`: $T$ maps forms to forms, and on forms
  $\mathrm{eval}(Tx)=\gamma_\omega(\mathrm{eval}\,x)$ with $u=d\theta$, $\gamma=a\theta$.
  Here `RQ` realizes $H_Q$ on functions invariant under $\operatorname{Ad}(u)(\Gamma)$.
- `restrictIsometry A S`: the restriction of a linear isometric equivalence
  $A:H\to H'$ to $S\to A(S)$.
- `testOperator μ ρ hρ hmeas f hf`: the integrated operator
  $\rho(f)=\int f(g)\rho(g)\,d\mu(g)$ of an integrable $f$, which is
  `Langlands.Analysis.integratedIsometricAction` of the bounded action.

## Results

- `twistCovariant_trans`: if $T$ is a twisted transfer for $\tau$ and $A$ an
  intertwiner back, then $A\circ T$ satisfies
  `TwistCovariant ρP τ ω` of `Langlands.TraceFormula.TwistedDiscrete.Basic`, that is
  $\rho_P(\tau g)\,(AT)=\omega(g)\,(AT)\,\rho_P(g)$.
- `continuous_of_norm_eq`: a norm-preserving $\rho(g)$ is continuous.
- `isTwistedTransfer_of_realizes`: if $T$ realizes $\gamma_\omega$, then $T$ is a
  twisted transfer for $\operatorname{Ad}(\gamma):y\mapsto a\theta(y)a^{-1}$. The
  covariance holds on forms by `rightAction_adjoint_transfer`, the injectivity and
  equivariance of the evaluations, and extends to $H_P$ by density and continuity.
- `eq_of_eval_eq`: two operators mapping forms to forms with the same evaluated
  values are equal (density and injectivity).
- `realizes_eq_of_mul_left`, `realizes_eq_of_mul_right` (**independence of $u$
  modulo $M(F)$ at the Hilbert level**): an operator with the values of $\gamma_\omega$
  for $mu$ ($m\in\operatorname{Ad}(u)(\Gamma)$) or for $um$ ($m\in\Gamma$) on forms equals
  the operator realizing $\gamma_\omega$ for $u$.
- `restrictIsometry_apply`, `summandCompression_conj`: if $T'A=AT$, the compression
  of $T'$ to $A(S)$ is the conjugate of the compression of $T$ to $S$ by
  `restrictIsometry A S`. The compression is
  `L2Factorization.summandCompression`: orthogonal projection after $T$, restricted
  to the closed subspace.
- `trace_summandCompression_conj`: in that situation the compression of $T'$ to
  $A(S)$ is trace class when that of $T$ to $S$ is, with the same trace
  (`L2Factorization.operatorTrace_conj`).
- `trans_conj` (**transport and cocycle**): with unitary $A=M_{P'|P}(0)$ and
  $B=M_{u.P'|u.P}(0)$, the transport $T'A=BT$ of $\gamma_\omega$ and the cocycle relation
  $M'B=AM$ give $(M'T')A=A(MT)$.
- `testOperator_intertwine`: an intertwiner $A$ of the representations intertwines
  their integrated operators, $\rho'(f)A=A\rho(f)$, since a linear isometry commutes
  with the Bochner integral.

## Analytic inputs isolated here

The hypotheses of these results are the analytic facts on the automorphic side that
this module takes as input:

1. a unitary $T:H_P\to H_{u.P}$ with `RealizesTransfer` (the operator $\gamma_\omega$
   extends to the completed spaces as an isometry; it preserves the Petersson norms
   since $|\omega|=1$ and the measure on $M(F)U_P(\mathbb A)\backslash G(\mathbb A)$ is
   transported by $g\mapsto u^{-1}g\gamma$);
2. a unitary intertwiner $M_{P|u.P}(0):H_{u.P}\to H_P$ (`IsIntertwiner`): the regularity
   of $M_{P|u.P}(\lambda)$ on the unitary axis and its unitarity at $\lambda=0$;
3. for the independence of $P$: unitary intertwiners $A=M_{P'|P}(0)$,
   $B=M_{u.P'|u.P}(0)$ with the transport relation $T'A=BT$ and the cocycle relation
   $M'B=AM$ (the functional equations of the intertwining operators at $\lambda=0$).

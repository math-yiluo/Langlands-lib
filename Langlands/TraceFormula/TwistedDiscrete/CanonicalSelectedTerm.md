# The $M=G$ term of the selected discrete part on the canonical $L^2$

This module applies the class expansion of
`Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace` to the selection
`canonicalSelectedParts` of `Langlands.TraceFormula.TwistedDiscrete.CanonicalSelection`,
at a level $K^V$ outside a finite set $V$ of finite places and for the restricted adelic
tests of `Langlands.TraceFormula.AdelicRestrictedTrace`. It identifies the $M=G$
contribution of $\pi_{\mathrm{disc},\nu}(c^V)$ with the trace of the compression used by
`DiscreteTermSeparation`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1205–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`): the
distribution $f_V\mapsto\operatorname{tr}\pi_{\mathrm{disc},\nu}(c^V)(f_V)$, where the
representation is restricted to its $K^V$-invariant vectors and the test outside $V$ is
the characteristic function of $K^V$. The $M=G$ term is the one with $M=G$ in the sum
over Levi subgroups defining $\rho_{t\text{-disc},\omega}$ (printed p. 1205), that is,
the twisted action on the discrete part of $L^2$ itself.

## Setting

$F$ is a number field and $G$ an affine group scheme over $F$, locally of finite type,
connected reductive (`hG`) and smooth of relative dimension $d$ (`hsmooth`).
$\rho$ is the right regular representation `canonicalL2RightAction` on
$L^2([G])$, $R(f)$ the integrated operator `canonicalIntegratedAction F G hG f hf` for
Haar measure on $G(\mathbb A_F)$.

- `awayPoints F G V` is the subgroup $G(\mathbb A^V)$ of points of $G(\mathbb A_F)$ whose
  coordinate at infinity and whose coordinates at the finite places of $V$ are $1$
  (`mem_awayPoints`).
- For open subgroups $L_p\le G(F_p)$, `CanonicalSelectedTrace.outside L V` is
  $K^V=\prod_{p\notin V}L_p$ (trivial at infinity and in $V$);
  `outside_le_awayPoints` shows $K^V\le G(\mathbb A^V)$.
- `levelSelectedParts hG hsmooth ν L V c` is
  `canonicalSelectedParts F G hG hsmooth ν (outside L V) (awayPoints F G V) c`: the
  isotypic parts of irreducible closed invariant subspaces of $L^2([G])$ with a nonzero
  $K^V$-fixed smooth vector, infinitesimal character $\nu$, and on whose $K^V$-fixed
  vectors the double-coset sums over $K^VgK^V$, $g\in G(\mathbb A^V)$, act by $c(g)$.
  The selection runs over all isotypic parts of the discrete part, so residual summands
  are retained along with cuspidal ones.
- `space_canonicalSelectedParts`: the closed span `SelectedTrace.space S` used in
  `DiscreteTermSeparation` is, for this selection, `canonicalSelectedSubspace`.
- The tests are `restrictedAdelicTest L V finf fs`:
  $f(x)=\mathbf 1_{K^V}(x^V)\,f_\infty(x_\infty)\prod_{p\in V}f_p(x_p)$ with $f_\infty$
  a function on $G(F_\infty)$ and $f_p$ Schwartz–Bruhat. This is the normalization
  outside $V$ of the source: outside $V$ the test is the characteristic function of
  $K^V$. Such a test is left $K^V$-invariant (`CanonicalSelectedTrace.leftInvariant`),
  which restricts the trace to $K^V$-fixed vectors.

## Results

Let $U$ be a linear isometric equivalence of $L^2([G])$ with
`TwistCovariant ρ θ ω U`. The analytic input of each result is the translate estimate
`HasTranslateEstimate ρ μ (space S) f` of `SelectedTrace` for the test $f$ and the
selected subspace; the module takes it as a hypothesis. The discrete trace statement
`DiscreteTwistedTraceStatement` is discharged by `discreteTwistedTrace`.

- `levelSelectedTerm_eq`: the compression of $R(f)\circ U$ to the selected subspace is
  trace class, and its trace equals `CanonicalSelectedTrace.term`, the sum over the
  selected isotypic parts $E$ with $U(E)=E$ of the trace of $R(f)\circ U$ on the
  $K^V$-fixed vectors of $E$ (`fixedTrace`).
- `levelSelectedTerm_hasSum`: the same as an unconditional sum (`HasSum`) over the
  $U$-fixed selected isotypic parts. Full isotypic parts index the sum; each term only
  involves their $K^V$-fixed vectors.
- `levelSelected_separation`: if $I_i$ is the selected $M=G$ term of the test $f_i$ plus
  a remainder $R_i$, then `DiscreteTermSeparation I R (fun i => R(f_i)) U S` holds for
  $S$ = `levelSelectedParts`.
- `levelSelected_ordinary`: for $\theta=\mathrm{id}$ and $U=\mathrm{id}$ every selected
  isotypic part contributes: the traces of $R(f)$ on the $K^V$-fixed vectors of all
  selected parts sum to the trace of the compression of $R(f)$.
- `levelSelected_pullback`: for an automorphism $\theta$ of $G(\mathbb A_F)$ with the
  hypotheses of `canonicalTwistIsometry`, the compression of the twisted operator
  `canonicalTwistedIntegratedAction` ($R(f)\circ I_\theta$) is trace class, with trace
  the sum over the selected parts fixed by $I_\theta$ of the traces on their
  $K^V$-fixed vectors. `canonicalTwistIsometry_mem_canonicalSelectedParts` gives the
  conditions under which $I_\theta$ permutes the selected parts.

## Scope

The translate estimate is a hypothesis. For a test whose archimedean factor is smooth
with compact support it is expected from Harish-Chandra's finiteness theorem (finitely
many $K_\infty$-types up to a bound occur, with polynomially bounded multiplicity, in the
part with fixed infinitesimal character and fixed level) together with the rapid decay
of the $K_\infty$-type expansion of a smooth test; this module does not prove it. The
scalar $|\det(1-\theta)_{|\mathcal A_G/\mathcal A_{\tilde G}}|^{-1}$, the twist by a
character $\lambda$ and the Fourier coefficient at $X=0$ do not appear here.

# Finite-rank tests on the twisted discrete part

This module proves `Langlands.TraceFormula.TwistedDiscrete.FiniteRankStatement` of
[the trace statements](TraceStatement.md). The setting is a norm-preserving representation
$\rho$ of a group $G$ on a complex Hilbert space $H$, a unitary operator $U$ with
$\rho(\theta g)\,U=\omega(g)\,U\,\rho(g)$ (`TwistCovariant ρ θ ω U`), and an operator $X$ in
the bicommutant of $\rho$ (`IsInBicommutant ρ X`). Write $D$ for `discretePart ρ`,
$U'$ for `U.toContinuousLinearEquiv.toContinuousLinearMap` and $R$ for the range of
$X\circ(D.\mathrm{subtypeL})$, the restriction of $X$ to $D$. The hypothesis is that $R$
is finite-dimensional. The conclusions are:

- the compression $(XU')_D$, that is `summandCompression (discretePart ρ) (X ∘L U')`, is
  trace class;
- the set of isotypic parts $E$ (members of `isotypicParts ρ hρ`) containing a vector $x$
  with $Xx\ne0$ is finite;
- its cardinality (`Set.ncard`) is at most $\dim R$ (`Module.finrank ℂ R`).

The source is the Hilbert space part of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, printed pp. 1203–1206
(`moeglin-waldspurger-2016-twisted-stabilization-2`), where $\rho_{\mathrm{disc}}(f)$
acts on the discrete spectrum together with the twisted operator
$\rho_{\mathrm{disc}}(\gamma,\omega)$ of p. 1204. The statement and its proof are derived;
the source does not write them out.

## Declarations

- `finiteRankStatement` proves `FiniteRankStatement.{uG, uH}`. It applies the reduction
  below to `transportStatement` ([the transport proof](TransportProof.md)), which proves
  `TransportStatement`, and to `isotypicDecomposition`
  ([the isotypic decomposition proof](IsotypicDecompositionProof.md)), which proves
  `IsotypicDecompositionStatement`.
- `finiteRankStatement_of_transport_of_isotypicDecomposition` proves
  `TransportStatement.{uG, uH} → IsotypicDecompositionStatement.{uG, uH} →
  FiniteRankStatement.{uG, uH}`. Both hypotheses are the statements of the module
  `Langlands.TraceFormula.TwistedDiscrete.TransportStatement`.
- A private auxiliary lemma: a bounded endomorphism of a Hilbert space whose range is
  finite-dimensional is trace class. It writes the operator as the inclusion of its range
  composed with the corestriction to the range, and applies
  `Langlands.Analysis.OperatorIdeals.operatorTrace_finite_compression`, which makes a
  composite through a finite-dimensional Hilbert space trace class.

## The proof

The reduction `finiteRankStatement_of_transport_of_isotypicDecomposition` uses only the
following consequences of its two hypotheses.

**Trace class.** The second conjunct of `TransportStatement` gives $U(D)=D$
(`twistImage U (discretePart ρ) = discretePart ρ`), so $Ux\in D$ for $x\in D$. For
$x\in D$ the compression sends $x$ to $P_D\,X(Ux)$, and $X(Ux)$ is the value of
$X\circ(D.\mathrm{subtypeL})$ at $Ux$, so it lies in $R$. Hence the range of $(XU')_D$
lies in the image of $R$ under the orthogonal projection $P_D$
(`(discretePart ρ).orthogonalProjectionOnto`). That image is finite-dimensional because
$R$ is, so the range of $(XU')_D$ is finite-dimensional
(`Submodule.finiteDimensional_of_le`) and the auxiliary lemma makes $(XU')_D$ trace class.
The twist matters only here: the other two conclusions do not involve $U$.

**The isotypic parts.** Let $E$ be an isotypic part, $E=E(V)$ for an irreducible $V$.
From `IsotypicDecompositionStatement`:

- $E\le D$ and $E$ is $\rho$-invariant (first item);
- $E$ is closed, being a topological closure, so $X$ maps $E$ into $E$ (last item, an
  operator in the bicommutant preserves closed invariant subspaces);
- if $E(V)\ne E(W)$ then $E(V)$ and $E(W)$ are orthogonal (second item).

**Finiteness and the bound.** Let $S$ be the set of isotypic parts $E$ with some $x\in E$
and $Xx\ne0$. Choose such an $x_E$ for each $E\in S$ (`choose`). The vector $Xx_E$ is
nonzero, lies in $E$ because $X$ preserves $E$, and lies in $R$ because $x_E\in E\le D$.
For distinct $E,F\in S$ the vectors $Xx_E\in E$ and $Xx_F\in F$ are orthogonal. Nonzero
pairwise orthogonal vectors are linearly independent
(`linearIndependent_of_ne_zero_of_inner_eq_zero`), so the family $(Xx_E)_{E\in S}$,
viewed in $R$, is linearly independent (`LinearIndependent.of_comp` with the inclusion
of $R$ into $H$). A linearly independent family in the finite-dimensional, hence
Noetherian, space $R$ is indexed by a finite type
(`LinearIndependent.finite_of_isNoetherian`), so $S$ is finite. Its cardinality is the
cardinality of the index type (`Nat.card_coe_set_eq`, `Nat.card_eq_fintype_card`), which
is at most $\dim R$ (`LinearIndependent.fintype_card_le_finrank`).

The bound counts every isotypic part on which $X$ is not zero, whether or not the twist
fixes it. The proof uses no closed span of isotypic parts and no trace formula: the terms
of proper Levi subgroups in a discrete distribution are not part of this statement.

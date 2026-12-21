# Changing the parabolic in the realized proper Levi terms

`RealizedStandardTermsIndependenceStatement` compares two choices of parabolics
in the [proper Levi remainder](Remainder.md). It states existence of the
operator data for both choices. For **any** such data and the same spectral
selection, trace class for the first family of compressions implies trace
class for the second family and equality of their traces, class by class.
When both index sets are finite, the two remainders agree.

## What changes

Fix `StandardTermsGeometry` over a number field $F$. For a Levi $M$
and a regular class represented by $u=d\theta$, write $P$ for the
chosen parabolic and $Q=u.P$ for its transport. A
`StandardTermsGeometry.Change` gives $P'$ and $Q'=u.P'$ with rational
transport for the same representative. Each presentation uses its own
Iwasawa measure and normalized cutoff. The changes $P\to P'$ and
$Q\to Q'$ preserve the embedded Levi and the parameter measures in
`InducingParabolic.Compatible`. The two return pairs $Q\to P$ and
$Q'\to P'$ have this compatibility by `Transport`.

`Change.leviData` replaces the adelic unipotent radical $U_P$ by
$U_{P'}$. The rational subgroup $M(F)$, the action on the real
parameter space and its distinguished subspace stay fixed. Consequently
the regular classes, their chosen representatives and the coefficients
in `ProperTerms.remainder` are definitionally the same. `Change.geometry`
uses equality of the two Levi embeddings to identify the rational image.

The continuous unitary character $\omega$ (called `χ` in the statement)
is trivial on $G(F)$ and on both $M(F)U_P(\mathbb A_F)$ and
$M(F)U_{P'}(\mathbb A_F)$. The continuous unitary twist $\xi$ is
trivial on the norm-one subgroup and satisfies
$\xi(\operatorname{Ad}(u)z)=\xi(z)\omega(z)$ on the canonical split
centre. These conditions are retained by the change of presentation.

## Operators and selection

`RealizationData` packages the evaluated actions, the identification of the
transported radical, the transfers for all $a\theta$, and the standard
unitary return maps at zero intertwining the twisted actions.
`RealizationData.terms` uses [the geometric construction](RealizedStandardTerms.md)
and `StandardTermsData.assemble` to obtain `ProperTerms`. Standardness is
tested by regular expansions on all square-integrable inducing forms,
including residual data.

The same measure $m$, adelic point $a$, and family of $m$-integrable
tests are used on both sides. The [selection](../Selection.md) uses the
same Lie group model, homomorphism $j$, infinitesimal character $\nu$,
subgroups $K,G^V$ and spherical data $c$ in each twisted action.
For $I=M_{P\mid Q}(0)$ and transfer $T$ at $a\theta$, the trace
concerns the compression of
$$
   (\xi\rho_P)(f)\, I\, T
$$
to the closed span of `selectedParts`. The integrability hypothesis and
the first `ProperTerms.TraceClassInput` are explicit. The statement makes
no finiteness assumption on the dimension of that span.

## Mathematical origin

This is a derived comparison for the proper terms in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`).
The weights are exactly those of `LeviDatum.coefficient`. The comparison
preserves each weight, independently of its normalization.

The existence clauses come from `RealizedStandardTermsStatement`.
For the standard changes $A=M_{P'\mid P}(0)$ and
$B=M_{Q'\mid Q}(0)$, the geometric transfer identity $T'A=BT$
and the [standard cocycle](StandardAtZeroIndependence.md) $I'B=AI$
give $I' T' A = A I T$. Intertwining for the common twist and
`selectedSubspace_map_linearIsometryEquiv` identify the second selected
space with the image of the first under $A$. These are the ingredients
of `weightedTrace_independent` applied to the assembled operators.
Neither the transfer identity nor the equality of selected spaces is an
additional hypothesis of the statement.

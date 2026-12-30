# Preserved Borel pairs over towers of fields

This module supplies the algebraic part of the local sign argument in
[SpecialLocalSignProof](SpecialLocalSignProof.md). Its starting point is
the preserved Borel pair in the definition of an $L$-pair in
[Prenorm](Prenorm.md). The comparison extends the methods of
[RationalQuasiSemisimple](RationalQuasiSemisimple.md) and
[OrbitalEndpointQuasiSemisimple](OrbitalEndpointQuasiSemisimple.md) to
a starting point defined over the algebraic closure.

## Moving a pair

`SpecialEndpoint.PreservesPair` means that the given endomorphism preserves
the two subgroup functors of a Borel pair over the given field.
`transport` carries the two inclusions through an intertwining isomorphism.
In particular, if $yd=p\theta(y)$, then $\operatorname{Int}(y)$
intertwines the twisted adjoint actions at $d$ and $p$. Its inverse
transports a preserved pair at $p$ to one at $d$. The lemma `extend` uses
geometricity of a Borel over an algebraically closed field, base change of
maximal tori and compatibility of the range functor with base change.

In `chart_pair` the special point $q$ belongs to an $L$-pair. Take $p$
in the original geometric group with $\psi(p)r=q$, where $\psi$ is the
inner group isomorphism and $r$ is the chart origin. The compatibility
of the twists gives
\[
 \psi\circ\operatorname{Int}(p)\theta
   =\operatorname{Int}(q)\theta^*\circ\psi.
\]
Pulling the preserved pair at $q$ back by $\psi$ supplies the one at $p$.

## Comparing over a common field

Given a tower $F\subset K\subset E$, the isomorphism
`towerBaseChangeIso` identifies $(G_K)_E$ with $G_E$. The proof checks
naturality for the twist by projecting through the two pullbacks. The
coefficient comparison in `tower_coeff` says that extending a $K$-point
and then applying this isomorphism has the same coefficients as applying
$K\to E$ directly. Inner conjugation is natural for this isomorphism, so
`tower_action` intertwines the two twisted adjoint actions. Consequently
`common_iff` tests preservation of a pair on $G_E$ with the point written
in the original coefficient coordinates (`commonAction`).

`quasiSemisimple_of_translate` now takes $E=\bar K$ and an embedding
$\bar F\to\bar K$ over $F$. It extends the pair over $\bar F$ and uses
the comparison first along $F\subset\bar F\subset\bar K$. In the
common coefficient group, `common_conjugate` transports the pair by the
inverse inner automorphism for the supplied twisted conjugacy. Applying
the comparison in reverse along $F\subset K\subset\bar K$ gives exactly
the pair required for quasi-semisimplicity over $K$.

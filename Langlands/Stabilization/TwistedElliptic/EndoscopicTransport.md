# Transport of the abelianized pre-endoscopic complex

Labesse, *Stable twisted trace formula: elliptic terms* (2004), §IV.3,
p. 517, uses the trivial action of the pre-endoscopic Weyl group on the
abelianization to compare characters in Definition IV.3.1. This module
spells out the comparison on the three-term model of `PreTorus`, using
the cochain convention of `CochainTransport`.

## Geometric data

`PreIndex` records an endoscopic torus, a dual point and a realization
of the pre-endoscopic coroot lattice. `Good` requires ellipticity and
the geometric, orbit and root system conditions. The space to compare
is the degree-zero hypercohomology of adelic classes for
\([A\to T_{\rm sc}\to V]\), where \(A=T_{\bar\kappa}\).

`I.Related J w` requires ambient conjugation inducing \(w\) on the
quotient tori, preservation of the geometric endoscopic root and coroot
pairs, and membership of \(w\sigma(w)^{-1}\) in the target endoscopic
Weyl group for every \(\sigma\). Here a conjugator \(x\) sends \(t\) to
\(xtx^{-1}\). Thus one uses the inverse of the element in IV.3.1 to
transport from the first index to the second, and tests the discrepancy
at the target. The discrepancy is the composite
\(w\circ\sigma_I\circ w^{-1}\circ\sigma_J^{-1}\).

## The induced map

A `Lift` records the corresponding geometric maps on \(T\), its covering
torus, the pre-endoscopic torus and the quotient \(V\). These maps
intertwine the arrows and agree with the specified ambient action.
As in `RationalTransport`, a `Correction` splits the Galois discrepancy
on \(T\) into two contributions. The first comes from a map \(Z_\sigma\)
to the target pre-endoscopic torus, trivial on the fixed centre. The
second comes from a map \(V_\sigma\) out of the quotient by the fixed
subgroup. The defect for two Galois elements lifts through the first
differential by \(W_{\sigma,\tau}\).

`Induces` specifies the resulting maps on adelic class representatives.
The corrections act after Galois, and the first is evaluated after
projecting from the covering torus to \(T\). The six maps must form a
`CoeffComplex.Transport`, so the cochain identities are included.
`Canonical` requires existence of the lifts, corrections and transports
and agreement of the induced maps on all classes for all these choices.
`canonical_unique` proves uniqueness of any such topological group
isomorphism by taking one set of witnesses and comparing pointwise.

`EndoscopicTransportStatement` asks for existence for related good
indices, compatibility with inverse and composition, and identity on
cohomology for every endoscopic Weyl element. The geometric and
cohomological parts are kept together in `Transports` for the subsequent
comparison of the descended characters.

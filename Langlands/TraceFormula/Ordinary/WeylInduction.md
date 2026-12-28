# Weyl translates in the transpose of induction

Arthur, *A stable trace formula. I. General expansions*, §3, p. 46,
describes the restriction of a generic induced representation to the
discrete inducing sets by a sum over \(W_0^N/W_0^M\). This module gives
the inclusion of those terms in the transpose under explicit hypotheses
on conjugation.

An `InducingFamilies.Point` records a source Levi, a discrete inducing
class and a relative twist. It forgets the copy index of an occurrence.
`Conull.eq_of_point` proves that for singleton induction the point
determines the occurrence.

For fixed source data \(M,\rho\) and target \(N\), `OutsideData.Conjugate`
specifies the translated discrete class, a linear isometry of relative
axes and equality of the two induced multisets almost everywhere.
It also specifies a bijection of the global fibres preserving discrete
coefficients and outside ratios, together with equality of the source
Weyl orders. For normalized axes the translated twists belong to any
chosen conull domains almost everywhere. `Conjugate.ae_occurrence`
then obtains the occurrence and its `Transport` from equality of
multisets and the singleton property on the original branch.

`WeylInduction` indexes such conjugates by Weyl cosets and requires
distinct linear maps into the common Euclidean space. Two different
maps can agree only on the kernel of their difference, a proper
subspace of Haar measure zero. There are only finitely many pairs.
`ae_injective` therefore proves injectivity of the map to inducing
points almost everywhere, and `ae_embedding` gives the corresponding
embedding into the retained occurrences with coefficient transport.
Surjectivity requires a separate exclusion of further inducing families.

# Realizing a central defect using a quasi-split torus choice

`Adelic.realization_of_quasiSplitTorusChoice` derives
`CentralDefectRealizationStatement` from `QuasiSplitTorusChoiceStatement`.
It applies the torus argument of [CriterionTorusReduction](CriterionTorusReduction.md)
after [transfer of the defect](CriterionDefectTransfer.md). Thus the group
\(H\) in which we choose a maximal torus is simply connected and quasi-split.
This gives a sufficient condition for the cochain lift in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), §IV.2, p. 515.

Let \(K=\overline F\) and suppose the central function \(z\) in \(H(K)\)
becomes the defect of a locally constant cochain over
\(K\otimes_F\mathbb A_F\). Three facts from
[CriterionCentralLevel](CriterionCentralLevel.md) make it possible to
choose the torus after receiving \(z\).

* `central_arguments` gives a finite Galois extension \(L/F\) such that
  \(z(\sigma,\tau)\) depends only on the restrictions to \(L\).
* `central_level` supplies a common nonzero exponent for the geometric
  center and a finite Galois extension \(D/F\). Over any larger finite
  Galois field, all geometric central points lift to points of every
  maximal \(F\)-torus of \(H\).
* `central_cocycle` gives the factor set identity from the adelic defect
  equation and centrality.

For these \(L,D\) choose a maximal torus \(t:T\to H\) and a finite Galois
splitting field \(E\) containing both fields, with the prescribed local
conditions on the cocharacter lattice. The map \(T(E)\to H(K)\) is
injective by the closed immersion and injectivity of scalar extension.
It intertwines restriction of the Galois action to \(E\) with the action
on \(H(K)\), by functoriality of \(t\) and `relativeExtend_conjugate`.
Its image contains every value of \(z\) by the choice of \(D\).

`solves_torus` uses the local conditions to solve the factor set problem
in the point representation of \(T(E)\). With the preceding map and
bounds, `realize_on_module` gives a locally constant geometric cochain
with defect \(z\). The transfer lemma then gives realization for every
simply connected group over the number field.

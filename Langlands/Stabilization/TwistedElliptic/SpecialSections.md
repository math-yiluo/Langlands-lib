# Sections and translations for two special points

`Enlargement.Related.exists_equiv` gives the set equivalence and endpoint
comparison in `SpecialEnlargementProjectionStatement`. Aligned geometric
adelic points act by right multiplication on the ambient cosets.
`Related.stabilizes` compares stabilizers for every such pair of multipliers.
`Related.translate` compares the translated points when both product cosets
belong to the special spaces. The argument uses the special spaces and section relation
of `SpecialSpace` and `SpecialMeasure`, and the geometry of the connected
central enlargement in `AdelicPrenorm`. It works for different stable
models, torus resolutions and enlargements. Neither special space is
assumed to have a point.

## Lifting the same group part

Write \(W=j_Q(y)\) for the diagonal point of the target enlargement
associated with the specified conjugator. For \(x\) in the first enlarged
group and \(t\) in the second, `Aligned P Q x t` asks that every local
expression of \(x\) as a central torus factor times \(j_P(g)\) give an
expression of \(t\) as a central torus factor times \(j_Q(g)\). All tests
are over the geometric adeles. In particular this definition requires no
global factorization of \(x\) in the central product.

Conjugation by \(y^{-1}\) identifies the two original stable subgroups
on every such test. To see this, rebase the test to the algebraic closure
and use `StableModel.range_conj` and the defining equality for the second
stable model. Now \(x,t\) are aligned exactly when \(x,W^{-1}tW\) satisfy
`TestIso.Matches` for this conjugation. `TestIso.exists_match` gives an
aligned \(t\) by triviality of the second auxiliary torus coset. Products
and inverses respect alignment, as does pulling back by Galois. For a
diagonal pair of images of an original group element the ambiguity in
the group part is the twisted centre on both sides, by
`StableModel.center_inf_range`.

## Admissibility and endpoints

Let \(A,B\) be the special pairs witnessing the identification and denote
the discrepancies by \(\Delta_\sigma\). By `Aligned.admissible_iff`,
admissibility of \(x\) means
\[
  \Delta_\sigma(x)j_P(A_\sigma)^{-1}\in I_P
\]
for all \(\sigma\). Indeed, factor \(A_\sigma=b_\sigma c_\sigma\) into a
central element of \(J_q\) and an element of \(I_q\). The central factor
alone gives the descent of \(q\). `discrepancy_mem_of_descent` allows this
particular central cochain to be used for an admissible representative.
Its image centralizes the entire enlarged stable subgroup, so one can
move it from the left to the right in the membership test and remove
the stable factor.

Write \(u_\sigma=y B_\sigma\sigma(y)^{-1}A_\sigma^{-1}\in I_q\).
The target test for \(W^{-1}t\) is the product
\[
  W^{-1}\bigl(\Delta_\sigma(t)j_Q(A_\sigma)^{-1}\bigr)W
  \cdot j_Q(y^{-1}u_\sigma^{-1}y).
\]
The first factor belongs to the target stable subgroup by alignment and
`TestIso.Matches.stable`, the second by the given identification. Thus
\(W^{-1}t\) is admissible. Applying the same subgroup comparison to the
section test for \(yg\) gives exactly the target test for \(g\).

The descent theorem `specialSpaceStatement` identifies the value of the
adelic chart at each endpoint with the corresponding twisted conjugate.
For \(W^{-1}t\) the expression simplifies to \(t^{-1}j_Q(q)\theta_Q(t)\).
On an fppf cover choose the same group part \(g\) of \(x,t\). Both chart
values there are \(g^{-1}q\theta(g)\), since the added central tori are
fixed by the twists. Cancel the cover and use injectivity of the chart.

## The graph and translations

Sections depend only on the left coset. They determine it as well. A
local group part of a representative gives a section, and containment in
the other section family puts the difference of the two representatives
in the enlarged stable subgroup on that cover. Membership descends by
closedness of the subgroup embedding. Consequently `Related` determines
at most one target point. The construction above supplies one for every
source point, and using \(y^{-1}\) gives the inverse.

For any specified representative \(x\) of a related pair we can replace
the target representative within its coset by \(W^{-1}t\) with \(t\)
aligned with \(x\). Right multiplication preserves equality of left cosets.
The product rule for alignment preserves the section test after right
multiplication. For `Related.translate`, the hypotheses `ha` and `hb`
identify the two products with the underlying cosets of given special
points. The preserved test then proves these points are related.
Admissibility of the products needs separate justification.
Applying the stable subgroup test to the multipliers conjugated by
\(x,t\) gives the equivalence of stabilizer membership, again for the
original representatives. These are group and section assertions. They
do not supply measures on a common group.

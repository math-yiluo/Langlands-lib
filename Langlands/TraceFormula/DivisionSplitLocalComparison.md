# The local points of the units of a split algebra and of `GL_n`

Module `Langlands.TraceFormula.DivisionSplitLocalComparison`.

## Setting

`E` is a number field, `A` a finite-dimensional `E`-algebra, `G' = Aˣ` its unit group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `p` a finite place of `E` with
completion `E_p = FiniteCompletion E p`, and `s : E_p ⊗[E] A ≃ M_n(E_p)` an isomorphism of
`E_p`-algebras (a matrix chart). `G'(E_p)` and `GL_n(E_p)` denote the local points
`PlaceGroupPoints E G' p` and `PlaceGroupPoints E GL_n p` of the two group schemes over `E`.

## Statements

* `divisionSplitLocalEquiv E A n p s : G'(E_p) ≃ₜ* GL_n(E_p)`: the isomorphism of topological
  groups induced by the chart.
* `localGLEquiv_divisionSplitLocalEquiv`: in the matrix coordinates `localGLEquiv E n p` of
  `GL_n(E_p)` the image of `x` is `s` applied to the unit `finiteAlgebraPlaceUnitEquiv E A p x`
  of `E_p ⊗[E] A`.
* `divisionSplitLocalEquiv_mem_glIntegralSubgroup_iff`: `x` lies in the preimage of the integral
  matrices `GeneralLinearGroup.integralSubgroup (Fin n) O_p` under
  `Units.mapEquiv s ∘ finiteAlgebraPlaceUnitEquiv E A p` if and only if its image lies in
  `glIntegralSubgroup E n p`.
* `corner_mul_comm_placeGroupPoints_split`: for a regular Haar measure on `G'(E_p)` and a
  compact open subgroup `U'` whose underlying subgroup is that preimage, the Hecke algebra
  `Hecke.HeckeAlgebra.Corner μ U'` is commutative.
* `finrank_fixedVectors_split_integral`: for such `U'`, the space of `U'`-fixed vectors of an
  irreducible admissible representation of `G'(E_p)` has dimension `0` or `1`.

## Proofs

`divisionSplitLocalEquiv` is the composite of
`finiteAlgebraLocalChartContinuousEquiv E A p s : G'(E_p) ≃ₜ* M_n(E_p)ˣ` (the points of `G'`
are the units of `E_p ⊗[E] A` with the module topology, and an algebra isomorphism of
finite-dimensional `E_p`-algebras with their module topologies is a homeomorphism; the product
topology of `M_n(E_p)` is its module topology) with the inverse of
`localGLHomeomorph E n p : GL_n(E_p) ≃ₜ* M_n(E_p)ˣ`. The coordinate formula holds by unfolding,
and the membership criterion follows from it because `glIntegralSubgroup` is by definition the
preimage of the integral matrices under `localGLEquiv`.

For commutativity, the image of `U'` is `glIntegralSubgroup E n p`, which is therefore compact
(it is open by `isOpen_glIntegralSubgroup`); the image of the measure is a regular Haar measure
on `GL_n(E_p)`. The Hecke algebra of `GL_n(E_p)` relative to `GL_n(O_p)` is commutative
(`corner_mul_comm_placeGroupPoints_generalLinear`), and commutativity passes to `U'` by
`Hecke.HeckeAlgebra.Corner.mul_comm_of_pullback`. The dichotomy for fixed vectors is
`Hecke.finrank_fixedVectors_eq_zero_or_one_of_corner_comm`.

## Origin

At a place where a central simple algebra splits, its unit group is identified with `GL_n` of
the local field by a matrix chart, and unramified representations of the two groups correspond;
this identification underlies the comparison of the automorphic spectra of `GL_n` and of a
division algebra outside the ramified places (Deligne–Kazhdan–Vignéras, *Représentations des
algèbres centrales simples p-adiques*, §B.1). The module provides it for the group-scheme
points used for local components of automorphic representations in the Library.

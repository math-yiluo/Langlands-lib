# Ordinary weights on a lower fibre of the scalar cuspidal spectrum

Module `Langlands.TraceFormula.CyclicScalarLowerFibreWeights` shows that the
ordinary weights of the factored cyclic comparison
(`cyclicScalarLowerWeight`, from `Langlands.TraceFormula.CyclicScalarSphericalInsertion`)
do not cancel on a family of lower summands whose cusps have the same
base-changed spherical spectra.

## General lemmas

* `prod_padRestrictedFiniteTests_eq`: if local functionals `D p` take the value
  one on the padding indicator at every place outside `t ∪ E`, the product over
  a finite level `u ⊇ t ∪ E` of `D p` applied to the padded tests
  (`padRestrictedFiniteTests`) is independent of `u`.
* `tsum_ofReal_mul_ne_zero`: a summable family `a i · c` with `a` nonnegative
  real, one positive term and `c ≠ 0` has nonzero sum.

## Lower summands

For the factored spectra `C` (`CyclicScalarFactoredSpectra`), finite tests `P`
at a level `t`, and a lower summand `Q`:

* `lower_unitTrace_eq_one`: outside the exceptional set of `C.lower Q`, the
  trace of the indicator of the integral subgroup is one (`unitFixedLine` of the
  restricted factors and `distribution_characteristic_of_mass_one`).
* `cyclicScalarLowerFiniteProduct`: the product of the local traces of the
  padded finite tests over `t ∪ exceptional`; `cyclicScalarLowerWeight_eq`:
  the ordinary weight is the scale times the archimedean trace times this
  product.
* `cyclicScalarLowerFiniteProduct_eq`: two lower summands whose local traces
  agree on the tests at the places of `t` and on the integral indicators
  outside `t` have equal finite products (both products extend to
  `t ∪ E_Q ∪ E_{Q₀}` by `prod_padRestrictedFiniteTests_eq`).
* `lower_distribution_eq_of_sameResidueDegreePowers`: given spectral
  presentations `Pr Q` of cusps `Sr Q` whose local traces are those of
  `C.lower Q` (as supplied by `cyclicScalarLowerSummandPresentations`), if the
  spectral systems of `Pr j` and `Pr Q₀` have the same residue-degree powers
  for `L`, the local traces of `C.lower j` and `C.lower Q₀` agree on tests
  supported on norm determinants (`cyclicFibreNormTrace`, module
  `Langlands.TraceFormula.CyclicFibreNormTrace`; the extension is Galois with
  cyclic group by `IsCyclicAlgebra.isGalois_and_zpowers`).
* `lower_unitTrace_eq_of_sameResidueDegreePowers`: in the same situation, at a
  place above which `L/K` is unramified the traces of the integral indicator
  agree. The indicator is the finite test of the unit of the spherical Hecke
  algebra (`baseSpectralSphericalTest_one`), supported on the integral
  subgroup (`mem_localIntegral_of_finiteSphericalTest_one_ne_zero`), whose
  determinants are norms (`det_mem_range_tensorNorm_of_unramified`).
* `tsum_cyclicScalarLowerWeight_ne_zero`: let `e : X → D.ordinary` index lower
  summands whose presentations have the same residue-degree powers as that of
  `Q₀ = e x₀`; assume `L/K` is unramified outside `t`, the tests of `P` at the
  places of `t` are supported on norm determinants, the finite product of `Q₀`
  is nonzero, the archimedean traces of all lower summands are nonnegative
  reals with that of `Q₀` nonzero, and the weights of the family are summable.
  Then the sum of the weights is nonzero. Each weight equals
  `scale · arch · Π₀`, with `Π₀` the finite product of `Q₀`, and
  `tsum_ofReal_mul_ne_zero` applies with the positive scales (`scale_pos`).

* `sameResidueDegreePowers_of_lowerFibre`: if the presentations `Pr Q` have
  the Satake property of `cyclicScalarLowerSummandPresentations` (a character
  of the spherical Hecke algebra at `p` satisfying the ratio formula against a
  nonzero trace of the integral indicator is the Satake character of the
  spectrum of `Pr Q` at `p`), the characters `χF j p` of the lower unit support
  at the level `s` satisfy the ratio formula, and `χF j p ∘ b p q = χF j₀ p ∘ b p q`
  for unramified base change homomorphisms `b p q` at all `p ∉ s` and `q | p`,
  then the presentations of `j` and `j₀` have the same residue-degree powers
  (`sameResidueDegreePowers_of_comp_eq`).

## Origin

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (Annals of Mathematics Studies 120, 1989), Chapter I, §6.3
(printed pp. 54–55): the right-hand side of (6.2) consists of the twists of
`π` by characters of `K^× N(A_L^×) \ A_K^×`, which have the traces of `π` on the
test functions used there. In the Library's formulation the archimedean
factors are kept in the weights; their nonnegativity (`CyclicScalarLowerArchimedeanPositivity`)
replaces the separation at infinity. The statements are derived content.

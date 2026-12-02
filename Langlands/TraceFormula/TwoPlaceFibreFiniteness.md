# Finiteness of the fibres of the two-place comparison

Module: `Langlands.TraceFormula.TwoPlaceFibreFiniteness`.

Setting: as in `Langlands.TraceFormula.TwoPlaceGlobalIdentity`, with `n = r + 1`. The two
statements give the finiteness hypotheses on the fibres used by `twoPlaceGlobalIdentity` and
`twoPlaceTraceIdentity_of_global`.

## Statements

* `finite_twoPlaceDivisionFibre`: let `A` be a central division algebra of dimension `(r + 1)²`
  over `E` (hypotheses `hcentral`, `hrank`, `hdiv`), which is a division algebra at `p₁` and `p₂`
  (every nonzero element of `E_{p_j} ⊗ A` is a unit). Let `P₁ i` be irreducible summands of
  `L²([G'])` forming a Hilbert sum, with factorization data `D₁ i`. Then, for a base summand `i₀`
  with infinite-dimensional `P₁ i₀`, the division fibre `twoPlaceDivisionFibre … i₀` is finite.
  This assumes `DivisionAlgebraRelativeHeckeClassFinitenessStatement`.
* `subsingleton_twoPlaceSplitFibre`: if the summands `P₂ j` of `L²([GL_{r+1}])` satisfy the strong
  multiplicity one clause of `GeneralLinearCuspidalTestSpectralExpansionStatement` (hypothesis
  `hsmo`), then the split fibre `twoPlaceSplitFibre … i₀` has at most one element.

## Proofs

*Division fibre.* This is `finite_divisionComparisonFibre` (module `DivisionComparisonFibre`) for
the identifications `twoPlaceLocalEquiv` off `T₀`. Off `T₀`, the charts are `s p`, the measures
`divisionLocalHaar` are regular with `U' p` of volume one, and `U' p` is the preimage of
`GL_n(O_p)`. The fibre of that lemma is the division fibre by definition of `twoPlacePullback`.
Every place of `T₀` is a division place (`p₁`, `p₂`) or a split place (through `s p`).

*Split fibre.* This is `subsingleton_heckeFibre` (module `SplitFibreSubsingleton`) for the family
of Hecke characters of `i₀` pulled back by `twoPlacePullback`, with the archimedean condition as the
extra predicate.

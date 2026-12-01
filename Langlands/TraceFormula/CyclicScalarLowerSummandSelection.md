# The lower summand of a split-centre-trivial cuspidal realization

Module `Langlands.TraceFormula.CyclicScalarLowerSummandSelection` states and
proves `CyclicScalarLowerSummandSelectionStatement`: a cuspidal operator
realization of `GL_{r+1}` over the base field of a cyclic extension that is
trivial on the split centre occupies exactly one member of the ordinary
cuspidal spectrum of fixed scalar cuspidal spectra. It is the base-field
counterpart of `CyclicScalarStableSummandStatement`, which selects a fixed
member of the twisted spectrum for a realization over the upper field.

## Statement

The data are number fields `K` and `L` with `L` a finite-dimensional
`K`-algebra, `r : ℕ`, a `K`-algebra automorphism `σ` of `L`, the assumption
that the adele quotient of `K` is compact, scalar cuspidal spectra
`D : CyclicScalarCuspidalSpectra K L r σ` and a cuspidal operator realization
`R : CuspidalOperatorRealization K r`.

Write `SF` for the cuspidal `L²` space of `GL_{r+1}` over `K` on the positive
rational quotient for the scalar torus `G_m → GL_{r+1}`
(`fullAEL2CuspidalSubmodule`). The field `D.ordinary` of `D` is a set of
irreducible closed invariant subspaces of `SF` whose Hilbert sum is `SF`.

`CyclicScalarLowerSummandSelectionStatement K L r σ D R` says: if
`IsTrivialOnSplitCentre R`, there is exactly one `Q : D.ordinary` for which
there is a `ℂ`-linear map `Φ : R.Space →ₗ[ℂ] SF` such that

* for every vector `f`, `Φ f` is the `L²` class of the continuous form
  `R.realization.toContinuous f`
  (`IsGeneralLinearFormClass K r Z zF (Φ f).val (R.realization.toContinuous f)`),
  and
* the closure of the range of `Φ` is `Q`.

In classical terms: a cuspidal automorphic representation of
`GL_{r+1}(𝔸_K)` whose central character is trivial on the positive real
scalars lies in `L²_cusp(A_G GL_{r+1}(K) \ GL_{r+1}(𝔸_K))`, and its image
there is one of the irreducible summands of any decomposition of this space
into irreducible closed summands.

`cyclicScalarLowerSummandSelection` proves the statement for all data. It
does not use the hypothesis `NumberField L`.

## Proof

* `generalLinearCuspidalForm_descends_of_splitCentre`
  (module `GeneralLinearCuspidalFormDescent`) shows that every form of `R` is
  the pullback of a continuous function on the positive rational quotient.
* With these descents, `generalLinearCuspidalRealizationSummand` gives a
  nonzero irreducible closed invariant subspace `P` of `SF` and a linear map
  `Φ` sending each vector to the `L²` class of its form, with closure of its
  range equal to `P`.
* The private lemma `lowerSelection_mem_of_hilbertSum` places `P` in
  `D.ordinary`. `unitarySchurHilbertSum` (second part) gives a member `Q` of
  the Hilbert sum `D.ordinary` and an isometric intertwiner from `P` to `Q`,
  and `generalLinearCuspidalMultiplicityOne` gives `P = Q`. The lemma is the
  argument of the private lemma `irreducible_mem_of_cuspidalHilbertSum` of
  `WeilCuspidalStableSummandSelection`, repeated here for `GL_{r+1}`.
* Uniqueness: a continuous function has at most one `L²` class
  (`IsGeneralLinearFormClass.unique`), so any second map `Ξ` with the same
  property equals `Φ`, and the closures of their ranges coincide.

## Mathematical origin

The argument is multiplicity one for the cuspidal spectrum of `GL_n` (the
Library's `GeneralLinearCuspidalMultiplicityOneStatement`, whose page cites
Shalika's theorem and Getz–Hahn, Theorem 11.4.3) together with Schur's lemma
for a Hilbert sum of irreducible unitary representations. The statement is
formulated for the spectra `CyclicScalarCuspidalSpectra` used in the
cyclic base change comparison, so that the selected member `Q` can be
inserted into the spectral expansions of that comparison.

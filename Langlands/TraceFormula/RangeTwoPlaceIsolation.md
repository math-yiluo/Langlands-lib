# Isolation of the split places in the comparison with a cuspidal factor at a division place

The module `Langlands.TraceFormula.RangeTwoPlaceIsolation` proves `rangeTwoPlaceIsolation`, the
version of `twoPlaceIsolation` (module `Langlands.TraceFormula.TwoPlaceIsolation`) without an
auxiliary place.

## Statement

Let `K₁`, `K₂` be finite types with maps `ι₁ k`, `ι₂ k` to the summands of `L²([G'])` and of
`L²([GL_n])`, with factorization data `D₁`, `D₂`, and let `T₀ ∋ p₁, p₂` be a finite set of finite
places. Suppose that for all test functions at the places of `isolationPlaces T₀ p₁ p₂ p₁`
(that is, `T₀ \ {p₁, p₂}`) the sums over `K₁` and `K₂` of the products of the characters at the
places of `T₀`, for the families `divisionTestFamily` and `splitTestFamily` with the auxiliary
place taken equal to `p₁`, agree. Then for every `k₀ ∈ K₁` the sums of the products of the
characters at `p₁` and `p₂`, over the members of `K₁` and of `K₂` whose characters at the
isolation places are those of `k₀` (through the charts, `divisionPlaceLabel`), agree.

## Proof

The test at the auxiliary place `p₁` of `splitTestFamily` is overwritten by the test at `p₁`
(`splitTestFamily_left`), so only the places of `T₀ \ {p₁, p₂}` carry varying tests. The
characters of the members at these places are separated by `sum_twoFamilyLabelFibre_eq`
(module `Langlands.TraceFormula.ProductCharacterIsolation`) with a one-point type in place of
the central characters at the auxiliary place.

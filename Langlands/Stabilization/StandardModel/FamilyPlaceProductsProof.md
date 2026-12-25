# Uniform probes for the critical comparison

`familyPlaceProducts` proves `FamilyPlaceProductsStatement`. The proof
is a deduction from the hypotheses of the statement; it uses no further
results.

* The private lemma `changeModels` proves
  `FamilyPlace.ModelIndependence`. The two expansions
  `FamilyCompanion.expansion` built from models `π` and `π'` share the
  index set, the disjoint union of the ordinary indices and the summands
  of the decomposition. On the ordinary summands the characters agree by
  definition. On a summand of the decomposition the field
  `FamilyCompanion.Models.trace` identifies both traces with the trace of
  the same operator, compressed first to the negative space and then to
  that summand. The coefficients agree as well, so the weighted terms are
  equal. The orbit block witnessing isolation for `π` is reused with all
  its probes for `π'`: only the outside vanishing and the entry formulas
  mention the terms and characters, and they are transferred along these
  equalities.
* For an arbitrary family `ε` of relative characters, the place
  expansion `CriticalPlace.atMember` at `ε` has the same local tests,
  basis and triviality predicate as at the constant family of trivial
  characters. So each localization in the cover given by
  `FamilyPlace.Covered` is, field by field, a localization for the
  expansion at `ε` with the same active indices. The first conclusion of
  `SupplementaryProductsStatement`, applied with `SupplementaryLemmas`,
  then gives isolation.
* For a finite set `T` of labels and `τ ∈ T`, the hypothesis
  `FamilySystem.AtPlace.StandardModels` at the constant family supplies
  standard traces indexed by `T` that realize the basis traces of its
  labels. The `standard` field of `SupplementaryLemmas` (standard trace
  interpolation, used with its `separation` and `interpolation` fields)
  yields a test on which these basis traces take any prescribed values;
  prescribe the indicator of `τ`. Evaluating at the elements of `T` gives
  the selection property.
* Finally `FamilyPlaceStatement` applies to the same data, with the
  `traces` and `leading` fields of `SupplementaryLemmas` and the two
  properties just proved. Its conclusion is exactly the critical-place
  comparison: a family of characters satisfying the packet expansions
  and `FamilyPlace.Ready`, with the vanishing of every coefficient when
  the left hand side is a scalar multiple of the signed sum.

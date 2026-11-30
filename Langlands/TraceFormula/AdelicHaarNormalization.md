# Haar normalization for finite sets of adelic factors

`AdelicHaarFactors.ofLocalMeasures` keeps the prescribed Haar measures at
the places of `S` and gives the local compact open subgroups volume one
outside `S`. For every finite `T ⊇ S`, `tailMeasure` is Haar on the
complementary factor with its compact open unit subgroup of volume one.
The product of the measures at `T` and on the complement, transported to
the adelic group, is proportional to ambient Haar. `ambient_eq_smul`
gives the same positive scalar for every `T`, by
`splitProductMeasure_enlarge`.

If ambient Haar is right invariant, the two-sided invariance descends
to every factor. The proofs use translations on the product in one
coordinate at a time and evaluate on measurable rectangles of positive
finite mass. These constructions specialize Haar uniqueness and
compact open normalization to the coordinates of a restricted product.
The volume-one convention is the one used in Henniart–Lemaire, II.6.2.
[Finite-set product measures](AdelicSplitMeasure.md)

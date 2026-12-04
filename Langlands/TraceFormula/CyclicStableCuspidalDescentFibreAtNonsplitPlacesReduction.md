# Cyclic stable descent with its fibre at two non-split places, from local matching

The module `Langlands.TraceFormula.CyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction`
states and proves that the local matching of cusp forms for a `σ`-stable supercuspidal
representation implies the cyclic stable descent with its fibre of norm-kernel twists at two
non-split supercuspidal places. It also proves that the two-place cuspidal descent implies
the descent with its fibre. Neither the premise nor the conclusion is proved here.

## The statement

`CyclicStableCuspidalDescentFibreAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW}` is the
proposition

`TwistedSupercuspidalCuspFormMatchingStatement.{uF, uF, uF} →
CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.{uF, uE, uV, uW}`.

- The premise, `Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingStatement`, is the
  matching of cusp forms. Let `K` be a nonarchimedean local field of characteristic zero and
  `L` a field that is a cyclic `K`-algebra of degree `l` with generator `σ`. Let `τ` be an
  irreducible supercuspidal representation of `GL_n(L)` with an isomorphism `A` of `τ` onto
  `τ^σ`. Then for all Haar measures there are concordant Schwartz–Bruhat functions `φ` on
  `GL_n(L)` and `f` on `GL_n(K)`, both with vanishing constant terms, such that
  `tr(τ(φ) ∘ A) ≠ 0`. The premise is taken with `K`, `L` and the space of `τ` all in the
  universe `uF` of the base number field. This is the form that
  `cyclicStableCuspidalDescentAtNonsplitPlacesReduction` uses when both number fields lie in
  `uF`.
- The conclusion is `CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement` at its four
  independent universes: Arthur–Clozel, Theorem III.4.2(d), for a cyclic extension `E/F` of
  number fields of prime degree `l` with generator `σ`, unramified at the infinite places, and
  for a cuspidal class `T` over `E` with unitary central character, stable under `σ`, with
  supercuspidal components at the unique places `w`, `w'` of `E` above two distinct finite
  places `v`, `v'` of `F`. Let `η` be a Hecke character of `F` with kernel the norms from `E`.
  The conclusion gives a cuspidal class `c` over `F` of which `T` is a weak base change, the
  twists of `c` by `η ^ i` for `i < l`, the description of every cuspidal class over `F` with
  weak base change `T` as one of these twists, and the uniqueness of the exponent.

The statement is derived. It is an implication between two Library statements, obtained by
following the proof below. Arthur and Clozel prove Theorem III.4.2(d) from the comparison of
the discrete parts of the two trace formulas. This implication instead takes the existence of
the descent from the simple trace formula comparison of their §I.6.3, applied at the two
non-split places, and the fibre from their Theorem III.3.1 and the count of equal pairs of
their Lemma III.4.3.

## The proof

`cyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction` proves the statement. It composes
two results. `cyclicStableCuspidalDescentAtNonsplitPlacesReduction.{uF, uV, uW}` turns the
premise into the two-place descent `CyclicStableCuspidalDescentAtNonsplitPlacesStatement`.
That statement has the fields, places and the first two hypotheses on `T` of the conclusion,
takes `F` and `E` in one universe, asks for both supercuspidal components in one spectral
presentation of `T`, and concludes with a cuspidal realization `S` over `F` with unitary
central character of which `T` is a weak base change.
`cyclicStableCuspidalDescentFibreAtNonsplitPlaces_of_twoNonsplitPlaces` derives the
conclusion from it in these steps.

1. *The Galois group.* `IsCyclicAlgebra σ l` gives `[E : F] = l` and that `E/F` is Galois
   (`IsCyclicAlgebra.isGalois`). `Gal(E/F)` has prime order `l`
   (`IsGalois.card_aut_eq_finrank`), so it is cyclic.
2. *One presentation.* The lemma `exists_presentation_supercuspidal_pair` finds one
   spectral presentation `P` of `T`, in the universe `uW`, whose local components at `w` and
   `w'` are both supercuspidal. For each place, `IsoClass.hasSupercuspidalComponent_iff` gives
   a presentation that is supercuspidal there. `cuspidalAllLocalIrreduciblePresentationExistence`
   gives a presentation whose local components are all irreducible and admissible, and
   `CuspidalSpectralPresentation.exists_small` moves it into `uW`. At each place
   `CuspidalSpectralPresentation.localComponent_isoClass_eq` identifies its local component
   with the given supercuspidal one, and supercuspidality passes along the identification
   (`LocalRealization.IsSupercuspidal.of_isoClass_eq`). The module
   `Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentReduction` has a private
   lemma with the same proof.
3. *The descent.* `exists_unitaryCuspidalDescent_of_twoNonsplitPlaces` (module
   `Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentReduction`) moves `E` into
   the universe of `F` by an `F`-algebra isomorphism, carries the generator, the two places with
   their uniqueness, the unitary central character, the stability and the two supercuspidal
   components along it, applies the two-place descent there, and reindexes the resulting
   spectral systems back to `E`. It gives a cuspidal realization `S` over `F` with unitary
   central character of which `T` is a weak base change. The class `c` of the conclusion is
   the class of `S` (clause 1).
4. *The twists exist.* `η` is trivial on the norms, hence so is `η ^ i`
   (`CyclicStableDescentReduction.isTrivialOnNorm_pow`), which therefore has finite order
   (`HeckeCharacter.IsTrivialOnNorm.hasFiniteOrder`). The twist of `c` by `η ^ i` exists
   (`IsoClass.isFiniteOrderDeterminantTwist_determinantTwist`) (clause 2).
5. *A twist has the same weak base change.* If `c'` is the twist of `c` by `η ^ i`, then `T` is
   a weak base change of `c'` (`cuspidalWeakBaseChangeNormTwist`, for a character trivial on
   the norms). This is the backward direction of clause 3.
6. *The fibre and the exponents.* `weakBaseChange_iff_existsUnique_normKernelTwist` (module
   `Langlands.Automorphic.Unramified.CyclicCuspidalDescentFibre`), applied with the pair
   multiplicity formula `cyclicWeakBaseChangePairMultiplicityUniverseZero`, the unitary
   central characters of `S` and `T` and the weak base change of step 3, says that a cuspidal
   class `c'` over `F` has `T` as a weak base change exactly when it is the twist of `c` by
   `η ^ i` for exactly one `i < l`. Its existence part gives the forward direction of clause
   3. For clause 4, let `c'` be the twist of `c` by `η ^ i` and by `η ^ j` with `i, j < l`. By
   step 5, `T` is a weak base change of `c'`, so the exponent is unique and `i = j`.

The module `Langlands.Automorphic.Unramified.CyclicCuspidalDescentFibre` proves step 6. It
compares the class `c'` with `c` through their common weak base change
(`CyclicStableDescentReduction.exists_sameResidueDegreePowers`) and Arthur–Clozel, Theorem
III.3.1 (`cyclicCuspidalFiber`), which gives a character `χ` trivial on the norms with `c'`
the twist of `c` by `χ`. By `HeckeCharacter.cyclicNormKernelCharacter`, `η` has order `l` and
`χ = η ^ i` for some `i < l`. Two exponents `i`, `j` with the same twist give a self-twist of
`c` by the norm-trivial character `η ^ j (η ^ i)⁻¹`; the singleton case of the pair
multiplicity formula of Lemma III.4.3, transported to number fields in `Type`, makes this
character trivial, and the order of `η` gives `i = j`.

The proof uses neither a CM field nor a complex conjugation of places. The local extensions at
`v` and `v'` may be ramified.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989). Retained source
`arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.

- Chapter III, Theorem 4.2(d), printed p. 202: if `Π` is cuspidal and `Π ≅ Π ∘ σ`, there is a
  cuspidal `π` lifting to `Π`; all such `π` are conjugate by tensor product with a power of
  `η`, and `π ≇ π ⊗ η`. The conclusion of `CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement`
  is this statement, restricted to cusps with two non-split supercuspidal places, in the
  Library's vocabulary of weak base change.
- Chapter III, Theorem 3.1, printed p. 201: two cuspidal representations whose local
  components have equal residue-degree powers at almost all places differ by a character
  trivial on `F^× N(𝔸_E^×)`. This is `cyclicCuspidalFiber`.
- Chapter III, Lemma 4.3, printed p. 204: the identity of partial Rankin–Selberg functions
  of two weak lifts with the product over the twists by `η ^ i`. Its count of equal pairs is
  the pair multiplicity formula; the singleton case excludes a nontrivial norm-trivial
  self-twist of the descent.
- Chapter I, §6.3, printed pp. 54–57: the separation argument of the simple trace formula
  comparison, with split auxiliary places. `cyclicStableCuspidalDescentAtNonsplitPlacesReduction`
  adapts it to two places with a single place above each, using the local matching premise.

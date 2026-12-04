# Cyclic stable descent with its fibre at two non-split supercuspidal places

`Langlands.TraceFormula.CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement` is a
proposition definition. It is Arthur–Clozel, Theorem III.4.2(d), for cuspidal classes with
supercuspidal components at two places that do not split: a weak descent, its twists by the
powers of a character with norm kernel, the description of all weak descents by these
twists, and the uniqueness of their exponents. The definition is not proved in this module.
The module proves that it implies
`Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentFibreStatement`
(`restrictedCyclicStableDescentFibre_of_nonsplitPlaces`).

Its universe parameters, in order, are `uF, uE, uV, uW`: `F` lives in `uF`, `E` in `uE`, and
`uV`, `uW` are the universes of the spectral presentations over `F` and over `E`.

## The statement

**Fields.** `F` and `E` are number fields and `E` is an `F`-algebra, unramified at the
infinite places (`IsUnramifiedAtInfinitePlaces F E`: no real place of `F` becomes complex
in `E`). The additive adele quotients of `F` and `E` are compact; these instance hypotheses
are required by the vocabulary of cuspidal classes. `σ : E ≃ₐ[F] E` and a prime `l` satisfy
`IsCyclicAlgebra σ l`: `[E : F] = l`, `σ` has order `l`, and the elements of `E` fixed by
`σ` are those of `F`. So `E/F` is cyclic of degree `l` with generator `σ`.

**The places.** `v` and `v'` are finite places of `F` with `v' ≠ v`. `w` is a place of `E`
above `v` and `w'` a place of `E` above `v'`. The hypotheses `∀ w'', w'' = w` and
`∀ w'', w'' = w'` say that each is the only place of `E` above its place of `F`: `v` and `v'`
do not split in `E`. They may be ramified.

**The character.** `η` is a Hecke character of `F` with `η.HasNormKernel E`: its kernel is
the group of norms from the idele classes of `E`. Such a character exists
(`HeckeCharacter.cyclicNormKernelCharacter`).

**The class.** `T` is a cuspidal realization over `E` of index `r` (matrix rank `r + 1`).
The hypotheses are:

1. `T` has unitary central character (`HasUnitaryCentralCharacter T`);
2. `T.isoClass` is `IsGaloisStable σ`: its conjugate by `σ` is itself;
3. `T.isoClass` has a supercuspidal component at `w.1`
   (`IsoClass.HasSupercuspidalComponent`: some spectral presentation of `T` has an
   irreducible supercuspidal local component there);
4. `T.isoClass` has a supercuspidal component at `w'.1`.

**Conclusion.** There is a cuspidal class `c` over `F` of index `r` such that:

1. `IsoClass.IsWeakBaseChangeOf T.isoClass c`: the class of `T` is a weak base change of
   `c` (equal-rank spectral systems whose Hecke eigenvalues correspond at almost all places,
   Arthur–Clozel, Definition III.1.1);
2. for every `i < l` there is a cuspidal class `c'` over `F` with
   `IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c'`, the twist of `c` by `η ^ i ∘ det`;
3. a cuspidal class `c'` over `F` has `T.isoClass` as a weak base change if and only if it is
   the twist of `c` by `η ^ i` for some `i < l`;
4. if `c'` is the twist of `c` by `η ^ i` and by `η ^ j`, with `i, j < l`, then `i = j`.

Since a twist of a fixed class by a fixed character is unique
(`IsoClass.IsFiniteOrderDeterminantTwist.target_unique`), clauses 2 to 4 say that the weak
descents of `T` are exactly `l` pairwise distinct classes, the twists of any one of them by
the powers of `η` below `l`.

## Comparison with the other statements

`CyclicStableCuspidalDescentAtNonsplitPlacesStatement` (same directory) has the same fields,
places and hypotheses 1 and 2, asks for both supercuspidal components in one spectral
presentation `P` of `T`, takes `F` and `E` in one universe, has no character `η`, and
concludes with a cuspidal realization `S` over `F` with unitary central character of which
`T` is a weak base change. Its conclusion is clause 1 with the unitarity of the descent. The
two forms of the supercuspidal hypotheses agree: the class-level form is the existence of a
presentation with a supercuspidal component, and a cuspidal realization has one presentation
whose components are all irreducible, so both components can be taken in one presentation.

`RestrictedCyclicStableDescentFibreStatement` has the same conclusion, with `[E : F]` in
place of `l`, for CM fields `F` and `E` with `E/F` Galois of prime degree, `v = v₀` a finite
place different from its complex conjugate and `v' = Harris.conjPlace F v₀`, and a class `T`
stable under every element of `Gal(E/F)`. `restrictedCyclicStableDescentFibre_of_nonsplitPlaces`
proves it from the present statement:

- a CM field is totally complex, so every infinite place of `F` is complex and `E/F` is
  unramified at the infinite places;
- `Gal(E/F)` has prime order `[E : F]` (`IsGalois.card_aut_eq_finrank`), so it is cyclic;
  a generator `σ` gives `IsCyclicAlgebra σ [E : F]`
  (`Langlands.BaseChange.isCyclicAlgebra_of_galois_generator`), and `T` is stable under it;
- `v₀ ≠ c(v₀)` gives the two distinct places; the remaining hypotheses are passed unchanged.

The CM structures and the complex conjugation are not used by the present statement: the
proof of clauses 2 to 4 (the route below) uses neither, and clause 1 needs only the two
non-split supercuspidal places.

## Route

The Library note `notes/harris/restricted-cyclic-inputs-route.md`, part R1, gives the route.
Clause 1 is `CyclicStableCuspidalDescentAtNonsplitPlacesStatement` (R1, steps 1 to 4), which
`cyclicStableCuspidalDescentAtNonsplitPlacesReduction` proves from the local matching of cusp
forms `Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingStatement`; it gives a
descent `S` with unitary central character. Clauses 2 to 4 follow from it (R1, step 5):

- *a twist has the same weak lift*: `cuspidalWeakBaseChangeNormTwist`, for a character
  trivial on the norms, such as `η ^ i`;
- *a class with the same weak lift is a twist*: the spectral systems of two descents have the
  same residue-degree powers (`CyclicStableDescentReduction.exists_sameResidueDegreePowers`),
  and `cyclicCuspidalFiber` (Arthur–Clozel, Theorem III.3.1) gives a twist by a character
  trivial on the norms, which is a power `η ^ i`, `i < l`, by
  `HeckeCharacter.cyclicNormKernelCharacter`;
- *the twists are distinct*: a self-twist `S ≅ S ⊗ (χ ∘ det)` of the unitary descent by a
  nontrivial character `χ` trivial on the norms is excluded by the pair multiplicity formula
  `cyclicWeakBaseChangePairMultiplicityUniverseZero` (the residue at `s = 1` of the
  Rankin–Selberg function of `T × T̃` against those of the twists of `S`), as in the proof of
  Arthur–Clozel, Theorem III.4.2(d), p. 207.

None of these steps uses the special places beyond clause 1.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter III (printed page = PDF page − 14):

- Definition 1.1, printed p. 199: weak base change by the Hecke eigenvalues at almost all
  places;
- Theorem 3.1, printed p. 201, for `E/F` cyclic: two cuspidal representations over `F` whose
  Satake parameters have the same `f_v`-th powers at almost all places differ by the twist by
  a character trivial on the norms from `E`;
- Theorem 4.2(d), printed p. 202, with its proof on pp. 202–210, for `E/F` cyclic of prime
  degree `ℓ`: if `Π` is cuspidal and `Π ≅ Π ∘ σ`, there is a cuspidal `π` lifting to `Π`; all
  such `π` are conjugate by tensor product by a power of `η`; and `π ≇ π ⊗ η`. Here `η` is a
  character of the idele classes of `F` vanishing exactly on the norms from `E`. As `ℓ` is
  prime, `π ≇ π ⊗ η` gives `π ≇ π ⊗ η^k` for `0 < k < ℓ`, which is clause 4.

The statement is derived: it is Theorem III.4.2(d), in the Library's vocabulary of weak base
change, for the classes with supercuspidal components at two places that do not split.
Arthur and Clozel prove the theorem for every cuspidal `Π` by comparing the full discrete
parts of the trace formulas; the hypothesis at two places is what the simple trace formulas
of the route need. Arthur and Clozel state no such restricted form.

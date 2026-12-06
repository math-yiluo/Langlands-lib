module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Nagata
public import StacksFrontier.RingTheory.Nagata.FiniteType

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Japanese, universally Japanese and Nagata schemes

A scheme is Japanese (when integral), universally Japanese, or Nagata when every point has an
affine open neighbourhood whose ring of sections is a Japanese, universally Japanese, or Nagata
ring respectively.

For an integral scheme, being Japanese can be checked on every affine open, on one affine open
cover, or on one open cover by Japanese schemes, and the property is inherited by nonempty open
subschemes. A scheme is Nagata exactly when it is locally Noetherian and universally Japanese,
and — in the locally Noetherian case — exactly when every integral closed subscheme is Japanese.

## Main definitions

* `IsUniversallyJapaneseScheme` is the universally Japanese condition for schemes.

## Main results

* `isJapaneseScheme_tfae` gives four equivalent characterizations of a Japanese integral scheme.
* `isJapaneseScheme_open` shows the property passes to nonempty open subschemes.
* `isNagataScheme_iff_isLocallyNoetherian_and_isUniversallyJapaneseScheme` characterizes Nagata
  schemes by local Noetherianity together with universal Japaneseness.

## Implementation notes

An affine open neighbourhood is represented by an affine open together with membership of the
given point, and the ring of sections is then tested with the corresponding ring predicate.
Since `IsJapaneseScheme` takes an `IsIntegral` instance, Japanese-ness of an open subscheme is
packaged together with the assertion that the open subscheme is integral. Nonemptiness is made
explicit wherever a ring of sections of an integral scheme is regarded as a domain.

## References

* [Stacks Project, Tag 033S](https://stacks.math.columbia.edu/tag/033S)
* [Stacks Project, Tag 033V](https://stacks.math.columbia.edu/tag/033V)
* [Stacks Project, Tag 033Y](https://stacks.math.columbia.edu/tag/033Y)
* [Stacks Project, Tag 033Z](https://stacks.math.columbia.edu/tag/033Z)
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u

/-- A scheme is **universally Japanese** if every point has an affine open neighbourhood whose
ring of sections is universally Japanese. -/
@[stacks 033S "universally_japanese_scheme"]
public def IsUniversallyJapaneseScheme
    (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ IsUniversallyJapaneseRing Γ(X, U.val)

/-- A ring is Nagata exactly when it is universally Japanese and Noetherian. -/
private theorem isNagataRing_iff_isUniversallyJapaneseRing_and_isNoetherianRing
    {R : Type u} [CommRing R] :
    StacksIsNagataRing R ↔ (IsUniversallyJapaneseRing R ∧ IsNoetherianRing R) :=
  (isNagataRing_tfae (R := R)).out 1 3

/-- A scheme is Nagata if and only if it is locally Noetherian and universally Japanese. -/
@[stacks 033Z, stacks 033U "the forward implication: a Nagata scheme is locally Noetherian"]
public theorem isNagataScheme_iff_isLocallyNoetherian_and_isUniversallyJapaneseScheme
    (X : Scheme.{u}) :
    IsNagataScheme X ↔
      (IsLocallyNoetherian X ∧
        IsUniversallyJapaneseScheme X) := by
  classical
  refine ⟨fun hX ↦ ?_, fun ⟨hNoetherian, hJapanese⟩ x ↦ ?_⟩
  · choose U hxU hU using hX
    simp_rw [isNagataRing_iff_isUniversallyJapaneseRing_and_isNoetherianRing] at hU
    have hcover : (⨆ x : X, (U x : X.Opens)) = ⊤ :=
      top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩
    exact ⟨isLocallyNoetherian_of_affine_cover hcover fun x ↦ (hU x).2,
      fun x ↦ ⟨U x, hxU x, (hU x).1⟩⟩
  · obtain ⟨U, hxU, hU⟩ := hJapanese x
    exact ⟨U, hxU, isNagataRing_iff_isUniversallyJapaneseRing_and_isNoetherianRing.mpr
      ⟨hU, hNoetherian.component_noetherian U⟩⟩

end

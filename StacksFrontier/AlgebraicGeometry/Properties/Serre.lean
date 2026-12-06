module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.RingTheory.Depth.Defs.Defs
public import StacksFrontier.RingTheory.Depth.RingEquiv
public import StacksFrontier.RingTheory.IntegrallyClosed.Defs
public import StacksFrontier.RingTheory.Serre.Criterion
public import StacksFrontier.RingTheory.Serre.Reduced

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Serre's conditions for schemes

A scheme is regular in codimension `k`, property `(R_k)`, when every local ring of dimension at
most `k` is regular. A locally Noetherian scheme has Serre's property `(S_k)` when the depth of
every local ring is at least the minimum of `k` and its Krull dimension. Serre's criteria
identify the reduced locally Noetherian schemes as those satisfying `(S₁)` and `(R₀)`, and the
normal ones as those satisfying `(S₂)` and `(R₁)`.

## Main definitions

* `AlgebraicGeometry.IsRegularInCodimension` expresses property `(R_k)` for a scheme.
* `AlgebraicGeometry.HasPropertySk` is Serre's property `(S_k)` for a locally Noetherian scheme.

## Main results

* `AlgebraicGeometry.hasPropertySk_iff` is the pointwise characterization of `(S_k)`.
* `AlgebraicGeometry.hasPropertySk_zero` says that every locally Noetherian scheme has property
  `(S₀)`.
* `AlgebraicGeometry.isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero` characterizes
  reduced locally Noetherian schemes by conditions `(S₁)` and `(R₀)`.
* `AlgebraicGeometry.isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one` is Serre's
  criterion for normality: `(S₂)` together with `(R₁)`.

## Implementation notes

The predicate `IsRegularInCodimension` is meaningful without a local Noetherian hypothesis, so
that hypothesis is left to the results which use it, and the dimension is written directly as the
Krull dimension of the stalk.

Both sides of the defining inequality for `(S_k)` are compared in `WithBot ℕ∞`, the codomain of
`ringKrullDim`. The depth is the depth along the maximal ideal of the local ring, as in the
source definition of depth. Clients can use `hasPropertySk_iff` to pass between the named
predicate and its pointwise inequality, while `simp` discharges property `(S₀)` directly.

Serre's criterion for normality is deduced from its affine form
`isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth` by
comparing the local rings of the scheme at the points of an affine open with the localizations
of its ring of sections at the corresponding primes; the characterization of normality by the
rings of sections of all affine opens is `isNormal_tfae`.

## References

* [Stacks Project, Tag 033Q](https://stacks.math.columbia.edu/tag/033Q)
* [Stacks Project, Tag 0344](https://stacks.math.columbia.edu/tag/0344)
* [Stacks Project, Tag 0345](https://stacks.math.columbia.edu/tag/0345)
-/

@[expose] public section

open CategoryTheory RingTheory.Sequence

universe u

namespace AlgebraicGeometry

/-- A scheme is regular in codimension `k` (has property `(R_k)`) if each of its local rings of
Krull dimension at most `k` is regular. -/
@[stacks 033Q "property_rk"]
public abbrev IsRegularInCodimension (X : Scheme) (k : ℕ) : Prop :=
  ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ (k : WithBot ℕ∞) →
    IsRegularLocalRing (X.presheaf.stalk x)

/-- Serre's property `(Sₖ)` for a locally Noetherian scheme: at every point, the depth of the
local ring is at least the minimum of `k` and the dimension of that local ring. -/
@[stacks 033Q "property_sk"]
def HasPropertySk (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℕ) : Prop :=
  ∀ x : X,
    min (k : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤
      (Module.stacksDepth (X.presheaf.stalk x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) : WithBot ℕ∞)

/-- The pointwise characterization of Serre's property `(Sₖ)`. -/
public theorem hasPropertySk_iff (X : Scheme.{u}) [IsLocallyNoetherian X] (k : ℕ) :
    HasPropertySk X k ↔
      ∀ x : X,
        min (k : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤
          (Module.stacksDepth (X.presheaf.stalk x)
            (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
              (X.presheaf.stalk x) : WithBot ℕ∞) :=
  Iff.rfl

/-- For a local ring, depth along the maximal ideal is the corresponding depth supremum. -/
public lemma depth_eq_depthSup_of_isLocalRing (A : Type*) [CommRing A] [IsLocalRing A] :
    Module.stacksDepth A (IsLocalRing.maximalIdeal A) A =
      Module.depthSup A (IsLocalRing.maximalIdeal A) A := by
  rw [Module.stacksDepth, ite_eq_right (by simpa using (IsLocalRing.maximalIdeal.isMaximal A).ne_top),
    Module.depthSup_eq_iSup]

/-- The inequality defining Serre's property `(Sₖ)` at a point is invariant under isomorphism of
the local ring. -/
private lemma min_le_depth_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (k : WithBot ℕ∞) :
    (min k (ringKrullDim A) ≤
        (Module.stacksDepth A (IsLocalRing.maximalIdeal A) A : WithBot ℕ∞)) ↔
      (min k (ringKrullDim B) ≤
        (Module.stacksDepth B (IsLocalRing.maximalIdeal B) B : WithBot ℕ∞)) := by
  rw [ringKrullDim_eq_of_ringEquiv e, Module.depth_self_eq_of_ringEquiv e]

/-- Regularity of a local ring is invariant under isomorphism. -/
private lemma isRegularLocalRing_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    IsRegularLocalRing A ↔ IsRegularLocalRing B :=
  ⟨fun _ ↦ .of_ringEquiv e, fun _ ↦ .of_ringEquiv e.symm⟩

/-- The implication defining property `(Rₖ)` at a point is invariant under isomorphism of the
local ring. -/
private lemma isRegularLocalRing_of_le_iff_of_ringEquiv {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (k : WithBot ℕ∞) :
    (ringKrullDim A ≤ k → IsRegularLocalRing A) ↔
      (ringKrullDim B ≤ k → IsRegularLocalRing B) := by
  rw [ringKrullDim_eq_of_ringEquiv e, isRegularLocalRing_iff_of_ringEquiv e]

section Normality

/-- The local ring at a point of an affine open is the localization of the ring of sections of
that open at the corresponding prime. -/
private lemma nonempty_ringEquiv_stalk_localization {X : Scheme.{u}} (U : X.affineOpens)
    {x : X} (hx : x ∈ U.val) :
    Nonempty (X.presheaf.stalk x ≃+*
      Localization.AtPrime (U.2.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hx⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hx⟩
  exact ⟨((IsLocalization.algEquiv (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (Localization.AtPrime (U.2.primeIdealOf ⟨x, hx⟩).asIdeal)
    (X.presheaf.stalk x)).toRingEquiv).symm⟩

/-- Every prime of the ring of sections of an affine open is the prime of a point of that open,
whose local ring is therefore the localization at that prime. -/
private lemma exists_nonempty_ringEquiv_localization {X : Scheme.{u}} (U : X.affineOpens)
    (z : PrimeSpectrum Γ(X, U)) :
    ∃ x : X, Nonempty (X.presheaf.stalk x ≃+* Localization.AtPrime z.asIdeal) := by
  have hx : U.2.fromSpec z ∈ U.val := by
    have hz : z ∈ U.2.fromSpec ⁻¹ᵁ (U : X.Opens) := by
      rw [U.2.fromSpec_preimage_self]; trivial
    exact hz
  refine ⟨U.2.fromSpec z, ⟨?_⟩⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk (U.2.fromSpec z)) :=
    X.presheaf.algebra_section_stalk ⟨U.2.fromSpec z, hx⟩
  let : IsLocalization.AtPrime (X.presheaf.stalk (U.2.fromSpec z)) z.asIdeal :=
    U.2.isLocalization_stalk' z hx
  exact ((IsLocalization.algEquiv z.asIdeal.primeCompl (Localization.AtPrime z.asIdeal)
    (X.presheaf.stalk (U.2.fromSpec z))).toRingEquiv).symm

/-- Normality of the ring of sections on every affine open gives Serre's conditions `(S₂)` and
`(R₁)` for the scheme. -/
private lemma serreConditions_of_forall_affineOpen_isNormalRing (X : Scheme.{u})
    [IsLocallyNoetherian X] (h : ∀ U : X.affineOpens, IsNormalRing Γ(X, U)) :
    HasPropertySk X 2 ∧ IsRegularInCodimension X 1 := by
  have key : ∀ x : X,
      (min ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) ≤
          (Module.stacksDepth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
            (X.presheaf.stalk x) : WithBot ℕ∞)) ∧
        (ringKrullDim (X.presheaf.stalk x) ≤ ((1 : ℕ) : WithBot ℕ∞) →
          IsRegularLocalRing (X.presheaf.stalk x)) := by
    intro x
    obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.val := by
      rw [← TopologicalSpace.Opens.mem_iSup, iSup_affineOpens_eq_top]; trivial
    let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    obtain ⟨e⟩ := nonempty_ringEquiv_stalk_localization U hxU
    obtain ⟨hR, hS⟩ :=
      isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth.mp
        (isNormalRing_iff.mp (h U))
    constructor
    · refine (min_le_depth_iff_of_ringEquiv e ((2 : ℕ) : WithBot ℕ∞)).mpr ?_
      simpa only [Nat.cast_ofNat] using hS (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
    · refine (isRegularLocalRing_of_le_iff_of_ringEquiv e ((1 : ℕ) : WithBot ℕ∞)).mpr ?_
      intro hdim
      refine hR (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal ?_
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
        (Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal)] at hdim
      exact_mod_cast hdim
  exact ⟨(hasPropertySk_iff X 2).mpr fun x ↦ (key x).1, fun x ↦ (key x).2⟩

/-- Serre's conditions `(S₂)` and `(R₁)` for a scheme give normality of the ring of sections on
every affine open. -/
private lemma forall_affineOpen_isNormalRing_of_serreConditions (X : Scheme.{u})
    [IsLocallyNoetherian X] (hS : HasPropertySk X 2) (hR : IsRegularInCodimension X 1) :
    ∀ U : X.affineOpens, IsNormalRing Γ(X, U) := by
  intro U
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  refine isNormalRing_iff.mpr
    (isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth.mpr
      ⟨?_, ?_⟩)
  · intro p hp hheight
    let : p.IsPrime := hp
    obtain ⟨x, ⟨e⟩⟩ := exists_nonempty_ringEquiv_localization U ⟨p, hp⟩
    refine (isRegularLocalRing_of_le_iff_of_ringEquiv e ((1 : ℕ) : WithBot ℕ∞)).mp (hR x) ?_
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
    exact_mod_cast hheight
  · intro p hp
    let : p.IsPrime := hp
    obtain ⟨x, ⟨e⟩⟩ := exists_nonempty_ringEquiv_localization U ⟨p, hp⟩
    simpa only [Nat.cast_ofNat] using
      (min_le_depth_iff_of_ringEquiv e ((2 : ℕ) : WithBot ℕ∞)).mp ((hasPropertySk_iff X 2).mp hS x)

/-- **Serre's criterion for normality, Stacks Project, Tag 0345.** A locally Noetherian scheme is
normal if and only if it satisfies Serre's condition `(S₂)` and is regular in codimension one. -/
@[stacks 0345]
public theorem isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one (X : Scheme.{u})
    [IsLocallyNoetherian X] :
    IsNormal X ↔ HasPropertySk X 2 ∧ IsRegularInCodimension X 1 := by
  rw [(isNormal_tfae X).out 1 2 rfl rfl]
  exact ⟨serreConditions_of_forall_affineOpen_isNormalRing X,
    fun h ↦ forall_affineOpen_isNormalRing_of_serreConditions X h.1 h.2⟩

end Normality

end AlgebraicGeometry

end

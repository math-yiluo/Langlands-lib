import Langlands.TraceFormula.TwistedParabolic.PinnedThreeStatement
import Langlands.TraceFormula.TwistedParabolic.BasedProof
import Langlands.Endoscopy.Truncation.PinnedBlocksProof
import Langlands.Endoscopy.Truncation.PinnedEquivarianceProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof

/-! # Twisted standard parabolics, signs and cutoffs on pinned GL₃: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.GeneralLinear GroupScheme.RealTorusSpace
open Endoscopy.Truncation Endoscopy.TwistedAubert Aubert.ActualCutComplex
open Aubert.General.RationalPointFamily.GL

section Reversal

variable (F : Type u) [Field F] {n : ℕ}

/-- A pinned involution of `GL_n` pulls the standard parabolic and the standard Levi of the
upper chamber indexed by the negated reversal of a set `J` of simple roots back to those
indexed by `J`. -/
theorem comap_standard_reverseCharacter
    {e : groupScheme (Fin n) (CommRingCat.of F) ≅ groupScheme (Fin n) (CommRingCat.of F)}
    (he : IsPinned e) {J : Set (characterLattice
      (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))))}
    (hJ : J ⊆ simpleRelativeRoots (diagonalTorus (Fin n) (CommRingCat.of F))
      (upperCocharacter F n)) :
    (standardParabolic (diagonalTorus (Fin n) (CommRingCat.of F)) (upperCocharacter F n)
        (reverseCharacter F n '' J)).comap e.hom =
      standardParabolic (diagonalTorus (Fin n) (CommRingCat.of F)) (upperCocharacter F n) J ∧
    (standardLevi (diagonalTorus (Fin n) (CommRingCat.of F)) (upperCocharacter F n)
        (reverseCharacter F n '' J)).comap e.hom =
      standardLevi (diagonalTorus (Fin n) (CommRingCat.of F)) (upperCocharacter F n) J := by
  obtain ⟨s, rfl⟩ := exists_cuts_blockSimpleRoots F n hJ
  have hν := upperCocharacter_strictAnti F n
  rw [reverseCharacter_blockSimpleRoots, standardParabolic_blockSimpleRoots F _ hν,
    standardParabolic_blockSimpleRoots F _ hν, standardLevi_blockSimpleRoots F _ hν,
    standardLevi_blockSimpleRoots F _ hν]
  exact ⟨he.reversesBlocks.parabolic s, he.reversesBlocks.levi s⟩

end Reversal

section Three

variable (F : Type u) [Field F]

local notation "G₃" => groupScheme (Fin 3) (CommRingCat.of F)
local notation "i₃" => diagonalTorus (Fin 3) (CommRingCat.of F)
local notation "ν₃" => upperCocharacter F 3
local notation "Δ₃" => simpleRelativeRoots i₃ ν₃
local notation "α₀" => simpleRootCharacter F (N := 3) 0
local notation "α₁" => simpleRootCharacter F (N := 3) 1
local notation "g₃" => isConnectedReductive_generalLinear F (Fin 3)
local notation "h₃" => isMaximalSplitTorus_diagonalTorus (n := Fin 3) F
local notation "V₃" => V (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin 3)))

private theorem three_simple : Δ₃ = {α₀, α₁} := by
  rw [Global.GeneralLinearStandardFamily.simpleRelativeRoots_eq]
  ext χ
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp
  · rintro (rfl | h)
    · exact ⟨0, rfl⟩
    · exact ⟨1, (Set.mem_singleton_iff.mp h).symm⟩

private theorem three_ne : α₀ ≠ α₁ :=
  fun h => (by decide : (0 : Fin (3 - 1)) ≠ 1) (simpleRootCharacter_injective F h)

private theorem zero_mem : α₀ ∈ Δ₃ := by
  rw [three_simple]
  exact Or.inl rfl

private theorem one_mem : α₁ ∈ Δ₃ := by
  rw [three_simple]
  exact Or.inr rfl

private theorem reverse_zero : reverseCharacter F 3 '' {α₀} = {α₁} := by
  rw [Set.image_singleton, reverseCharacter_simpleRootCharacter]
  rfl

private theorem reverse_one : reverseCharacter F 3 '' {α₁} = {α₀} := by
  rw [Set.image_singleton, reverseCharacter_simpleRootCharacter]
  rfl

private theorem parabolic_top : standardParabolic i₃ ν₃ Δ₃ = ⊤ :=
  (standardParabolicEndpoints F G₃ g₃ _ i₃ h₃ ν₃ (upperCocharacter_generic F 3)).2.2.1

private theorem parabolic_ne :
    standardParabolic i₃ ν₃ {α₀} ≠ standardParabolic i₃ ν₃ {α₁} := by
  intro h
  have hinj := (standardParabolicOrder F G₃ g₃ _ i₃ h₃ ν₃ (upperCocharacter_generic F 3)).2
  have hJ : (⟨{α₀}, Set.singleton_subset_iff.mpr (zero_mem F)⟩ :
      {J : Set _ // J ⊆ Δ₃}) = ⟨{α₁}, Set.singleton_subset_iff.mpr (one_mem F)⟩ := hinj h
  exact three_ne F (Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val hJ))

private theorem card_orbit_one : Nat.card (Orbit (1 : Equiv.Perm Δ₃)) = 2 := by
  have hb : Function.Bijective (orbit (1 : Equiv.Perm Δ₃)) := by
    refine ⟨fun x y h => Equiv.Perm.sameCycle_one.mp (Quotient.exact h), fun o => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    exact ⟨x, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_coe_set_eq, three_simple,
    Set.ncard_pair (three_ne F)]

private theorem exponent_one : exponent (1 : Equiv.Perm Δ₃) ∅ = 2 := by
  rw [exponent, Set.compl_empty, Nat.card_univ, card_orbit_one]

variable {F}

private theorem exchange {e : G₃ ≅ G₃} (he : IsPinned e) :
    (standardParabolic i₃ ν₃ {α₁}).comap e.hom = standardParabolic i₃ ν₃ {α₀} ∧
    (standardParabolic i₃ ν₃ {α₀}).comap e.hom = standardParabolic i₃ ν₃ {α₁} := by
  have h₀ := (comap_standard_reverseCharacter F he
    (Set.singleton_subset_iff.mpr (zero_mem F))).1
  have h₁ := (comap_standard_reverseCharacter F he
    (Set.singleton_subset_iff.mpr (one_mem F))).1
  rw [reverse_zero] at h₀
  rw [reverse_one] at h₁
  exact ⟨h₀, h₁⟩

private theorem fixesPair {e : G₃ ≅ G₃} (he : IsPinned e) : FixesPair i₃ ν₃ e := by
  have h := comap_standard_reverseCharacter F he (Set.empty_subset Δ₃)
  rw [Set.image_empty] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem preserves_iff {e : G₃ ≅ G₃} (he : IsPinned e) :
    ∀ J ⊆ Δ₃, Preserves e (standardParabolic i₃ ν₃ J) ↔ J = ∅ ∨ J = Δ₃ := by
  intro J hJ
  have hJ' := hJ
  rw [three_simple, Set.subset_pair_iff_eq] at hJ'
  constructor
  · intro hP
    rcases hJ' with rfl | rfl | rfl | h
    · exact Or.inl rfl
    · exact absurd (hP.trans (exchange he).2) (parabolic_ne F)
    · exact absurd (hP.trans (exchange he).1).symm (parabolic_ne F)
    · exact Or.inr (h.trans (three_simple F).symm)
  · rintro (rfl | rfl)
    · exact (fixesPair he).1
    · have h := (comap_standard_reverseCharacter F he (subset_refl _)).1
      rw [reverseCharacter_simpleRelativeRoots] at h
      exact h.symm

private theorem based_three {e : G₃ ≅ G₃} (he : IsPinned e) :
    Nonempty (BasedAction i₃ ν₃ e) ∧ ∀ β : BasedAction i₃ ν₃ e, β.Transports :=
  based F G₃ g₃ _ i₃ h₃ ν₃ (upperCocharacter_generic F 3) e (fixesPair he)

private theorem torus_zero {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) :
    characterLattice.congr β.torus α₀ = α₁ := by
  have hc : characterLattice.congr β.torus α₀ ∈ Δ₃ := (β.simple α₀).mpr (zero_mem F)
  rw [three_simple] at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with hc | hc
  · exfalso
    have ht := ((based_three he).2 β {α₀} (Set.singleton_subset_iff.mpr (zero_mem F))).1
    rw [BasedAction.image, Set.image_singleton, hc, (exchange he).2] at ht
    exact parabolic_ne F ht
  · exact hc

private theorem torus_one {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) :
    characterLattice.congr β.torus α₁ = α₀ := by
  have hc : characterLattice.congr β.torus α₁ ∈ Δ₃ := (β.simple α₁).mpr (one_mem F)
  rw [three_simple] at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with hc | hc
  · exact hc
  · exfalso
    apply three_ne F
    apply (characterLattice.congr β.torus).injective
    rw [torus_zero he β, hc]

private theorem perm_ne {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) :
    β.perm ≠ 1 := by
  intro h
  have hp := congrArg (fun σ : Equiv.Perm Δ₃ => (σ ⟨α₀, zero_mem F⟩).val) h
  simp only [BasedAction.perm_val, Equiv.Perm.coe_one, id_eq, torus_zero he β] at hp
  exact three_ne F hp.symm

private theorem orbit_eq {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) (x : Δ₃) :
    orbit β.perm x = orbit β.perm ⟨α₀, zero_mem F⟩ := by
  obtain ⟨x, hx⟩ := x
  have hx' := hx
  rw [three_simple] at hx'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
  rcases hx' with rfl | rfl
  · rfl
  · have hp : β.perm ⟨α₁, hx⟩ = ⟨α₀, zero_mem F⟩ :=
      Subtype.ext (by rw [BasedAction.perm_val, torus_one he β])
    have hs : Equiv.Perm.SameCycle β.perm ⟨α₁, hx⟩ (β.perm ⟨α₁, hx⟩) :=
      Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    rw [hp] at hs
    exact Quotient.sound hs

private theorem card_orbit {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) :
    Nat.card (Orbit β.perm) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨orbit β.perm ⟨α₀, zero_mem F⟩, fun o => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep o
  exact orbit_eq he β x

private theorem index_eq {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) :
    ∀ I : Index β.perm, I = ∅ ∨ I = Set.univ := by
  have := (Nat.card_eq_one_iff_unique.mp (card_orbit he β)).1
  intro I
  rcases I.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr h.eq_univ

private theorem roots_empty {e : G₃ ≅ G₃} (β : BasedAction i₃ ν₃ e) :
    roots β.perm ∅ = ∅ := by
  ext x
  simp [roots]

private theorem roots_univ {e : G₃ ≅ G₃} (β : BasedAction i₃ ν₃ e) :
    roots β.perm Set.univ = Δ₃ := by
  ext x
  simp [roots]

private theorem exponent_empty {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) :
    exponent β.perm ∅ = 1 := by
  rw [exponent, Set.compl_empty, Nat.card_univ, card_orbit he β]

private theorem exponent_univ {e : G₃ ≅ G₃} (β : BasedAction i₃ ν₃ e) :
    exponent β.perm Set.univ = 0 := by
  rw [exponent, Set.compl_univ]
  simp

private theorem sign_empty {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e) :
    (-1 : ℤ) ^ exponent β.perm ∅ = -1 := by
  rw [exponent_empty he β, pow_one]

private theorem sign_univ {e : G₃ ≅ G₃} (β : BasedAction i₃ ν₃ e) :
    (-1 : ℤ) ^ exponent β.perm Set.univ = 1 := by
  rw [exponent_univ β, pow_zero]

private theorem tauHat_three {e : G₃ ≅ G₃} (he : IsPinned e) (β : BasedAction i₃ ν₃ e)
    (D : RelativeRootReflectionData i₃) (v : V₃) :
    tauHat g₃ h₃ D β.perm ∅ v =
        (if 0 < ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₀ v +
          ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₁ v then 1 else 0) ∧
      tauHat g₃ h₃ D β.perm Set.univ v = 1 := by
  have := (Nat.card_eq_one_iff_unique.mp (card_orbit he β)).1
  have hroots (o : Orbit β.perm) : roots β.perm {o} = Δ₃ := by
    ext x
    simp only [roots, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  have hmem (o : Orbit β.perm) : members g₃ h₃ β.perm o = {α₀, α₁} := by
    ext x
    rw [members, Set.Finite.mem_toFinset, hroots, three_simple]
    simp
  have hw (o : Orbit β.perm) : orbitWeight g₃ h₃ D β.perm o v =
      (2 : ℝ)⁻¹ * (ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₀ v +
        ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₁ v) := by
    rw [orbitWeight, hmem, Finset.card_pair (three_ne F), Finset.sum_pair (three_ne F)]
    simp [mul_add]
  constructor
  · rw [tauHat, strict]
    have hiff : (∀ o : ↥((∅ : Set (Orbit β.perm))ᶜ),
        0 < project g₃ h₃ D β.perm ∅ v o) ↔
        0 < ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₀ v +
          ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₁ v := by
      constructor
      · intro h
        have h' := h ⟨orbit β.perm ⟨α₀, zero_mem F⟩, by simp⟩
        rw [project, LinearMap.pi_apply, hw] at h'
        linarith
      · intro h o
        rw [project, LinearMap.pi_apply, hw]
        linarith
    by_cases hc : 0 < ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₀ v +
        ArthurRelative.weight g₃ h₃ ν₃ D Δ₃ α₁ v
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  · rw [tauHat, strict, ite_eq_left]
    intro o
    exact absurd o.2 (by simp)

end Three

/-- On split `GL₃` with a pinned involution, the stable standard parabolics, the exchange of
the two maximal standard parabolics, the orbit indices, the signs and the twisted cutoffs. -/
theorem pinnedThree : PinnedThreeStatement.{u} := by
  intro F _ e he
  exact ⟨three_simple F, three_ne F, fixesPair he, (based_three he).1, preserves_iff he,
    (exchange he).1, (exchange he).2, parabolic_top F, card_orbit_one F, exponent_one F,
    fun β => ⟨torus_zero he β, torus_one he β, perm_ne he β, card_orbit he β, index_eq he β,
      roots_empty β, roots_univ β, exponent_empty he β, exponent_univ β,
      sign_empty he β, sign_univ β, fun D v => tauHat_three he β D v⟩⟩

end Langlands.TraceFormula.TwistedParabolic

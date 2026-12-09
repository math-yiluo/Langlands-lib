import Langlands.TraceFormula.UnitarySubalgebraCoset
import Langlands.Shimura.Unitary.UnitaryTwistedNorm

/-!
# The integral twisted coset condition for the automorphism `x ↦ σ(x)⁻¹`

Let `A` be a `k`-algebra with an involution `σ` (reversing products), `θ(x) = σ(x)⁻¹` the
automorphism `σ.inverseUnits` of `Aˣ`, `N(δ) = δ θ(δ)` the twisted norm and
`α(x) = δ σ(x) δ⁻¹` (`twistUnits` on units, `AlgebraInvolution.twistLinear` on `A`). Let `K` be a
subgroup of `Aˣ` preserved by `σ` and `δ ∈ K`. Suppose the coset condition at `N(δ)` in `Aˣ`:
every `x` with `x⁻¹ N(δ) x ∈ K` lies in `Z(N(δ)) K`. Suppose also that every `α`-fixed element of
`Z(N(δ)) ∩ K` is `α(w) w` for some `w ∈ Z(N(δ)) ∩ K`. Then every `x` with `x⁻¹ δ θ(x) ∈ K` lies in
`C_θ(δ) K` (`isTwistedCosetCondition_inverseUnits_of_units`). Both conditions are one inclusion,
not an equality of sets.

For `K = R^×`, `R` an `O`-subalgebra preserved by `σ` with `δ, δ⁻¹ ∈ R`, the norm condition
holds when `O` is a complete noetherian local ring with finite residue field, `R` is a finite
`O`-module, `R ∩ Z(N(δ))` is commutative, `σ` acts on the scalars through a ring automorphism `c`
of `O`, and some `τ ∈ R ∩ Z(N(δ))` has `τ - α(τ)` invertible in `R`
(`exists_twistNorm_of_mem_subalgebraUnits`). Together with the coset condition at `N(δ)` in
`Aˣ`, which remains a hypothesis, this gives the twisted coset condition
(`isTwistedCosetCondition_inverseUnits_subalgebraUnits`).
See `TwistedSubalgebraCoset.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

open Langlands.Shimura Langlands.Algebra IsLocalRing

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (σ : AlgebraInvolution k A)

section Correction

/-- The unit `δ σ(x) δ⁻¹`. Its value in `A` is `σ.twistLinear δ x`. -/
def twistUnits (δ x : Aˣ) : Aˣ := δ * σ.units x * δ⁻¹

theorem twistUnits_val (δ x : Aˣ) : (twistUnits σ δ x : A) = σ.twistLinear δ (x : A) := rfl

variable {σ}

theorem inverseUnits_eq_inv_units (x : Aˣ) : σ.inverseUnits x = (σ.units x)⁻¹ :=
  σ.units_inv x

theorem twistUnits_mul (δ x y : Aˣ) :
    twistUnits σ δ (x * y) = twistUnits σ δ y * twistUnits σ δ x := by
  simp only [twistUnits, σ.units_mul]
  group

theorem twistUnits_inv (δ x : Aˣ) : twistUnits σ δ x⁻¹ = (twistUnits σ δ x)⁻¹ := by
  simp only [twistUnits, σ.units_inv]
  group

/-- The square of `twistUnits σ δ` is conjugation by the twisted norm. -/
theorem twistUnits_twistUnits (δ x : Aˣ) :
    twistUnits σ δ (twistUnits σ δ x) = σ.twistedNorm δ * x * (σ.twistedNorm δ)⁻¹ := by
  simp only [twistUnits, AlgebraInvolution.twistedNorm, inverseUnits_eq_inv_units, σ.units_mul,
    σ.units_inv, σ.units_units]
  group

/-- `twistUnits σ δ` sends the twisted norm to its inverse. -/
theorem twistUnits_twistedNorm (δ : Aˣ) :
    twistUnits σ δ (σ.twistedNorm δ) = (σ.twistedNorm δ)⁻¹ := by
  simp only [twistUnits, AlgebraInvolution.twistedNorm, inverseUnits_eq_inv_units, σ.units_mul,
    σ.units_inv, σ.units_units]
  group

/-- `twistUnits σ δ` preserves the units commuting with the twisted norm. -/
theorem twistUnits_commute (δ : Aˣ) {x : Aˣ} (hx : Commute x (σ.twistedNorm δ)) :
    Commute (twistUnits σ δ x) (σ.twistedNorm δ) := by
  have h := congrArg (twistUnits σ δ) hx.eq
  rw [twistUnits_mul, twistUnits_mul, twistUnits_twistedNorm] at h
  exact Commute.inv_right_iff.mp h.symm

/-- On units commuting with the twisted norm, `twistUnits σ δ` is an involution. -/
theorem twistUnits_twistUnits_of_commute (δ : Aˣ) {x : Aˣ} (hx : Commute x (σ.twistedNorm δ)) :
    twistUnits σ δ (twistUnits σ δ x) = x := by
  rw [twistUnits_twistUnits, ← hx.eq, mul_inv_cancel_right]

/-- Twisted conjugation by `x` multiplies `δ` on the left by the inverse of `α(x) x`. -/
theorem inverseUnits_twistedConj_eq (δ x : Aˣ) :
    x⁻¹ * δ * σ.inverseUnits x = (twistUnits σ δ x * x)⁻¹ * δ := by
  rw [inverseUnits_eq_inv_units]
  simp only [twistUnits]
  group

omit [CommRing k] [Algebra k A] in
/-- An element of the centralizer of `g` in `Aˣ` commutes with `g`. -/
theorem commute_of_mem_twistedCentralizer_id {g x : Aˣ}
    (hx : x ∈ twistedCentralizer (MonoidHom.id Aˣ) g) : Commute x g := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply] at hx
  change x * g = g * x
  calc x * g = x * (x⁻¹ * g * x) := by rw [hx]
    _ = g * x := by group

omit [CommRing k] [Algebra k A] in
/-- A unit commuting with `g` lies in the centralizer of `g` in `Aˣ`. -/
theorem mem_twistedCentralizer_id_of_commute {g x : Aˣ} (hx : Commute x g) :
    x ∈ twistedCentralizer (MonoidHom.id Aˣ) g := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, ← hx.eq, ← mul_assoc,
    inv_mul_cancel, one_mul]

/-- **The twisted coset condition from the coset condition at the norm.** Let `K` be a subgroup
of `Aˣ` stable under `σ` and `δ ∈ K`. If every `x ∈ Aˣ` with `x⁻¹ N(δ) x ∈ K` lies in
`Z(N(δ)) K`, and every `u ∈ Z(N(δ)) ∩ K` with `α(u) = u` is `α(w) w` for some
`w ∈ Z(N(δ)) ∩ K`, where `α(x) = δ σ(x) δ⁻¹`, then every `x ∈ Aˣ` with `x⁻¹ δ σ(x)⁻¹ ∈ K` is
`c k` with `c` in the twisted centralizer of `δ` and `k ∈ K`. -/
theorem isTwistedCosetCondition_inverseUnits_of_units {K : Subgroup Aˣ} {δ : Aˣ} (hδ : δ ∈ K)
    (hK : IsTwistedCosetCondition (MonoidHom.id Aˣ) (σ.twistedNorm δ) (K : Set Aˣ))
    (hσ : ∀ g ∈ K, σ.units g ∈ K)
    (hnorm : ∀ u ∈ twistedCentralizer (MonoidHom.id Aˣ) (σ.twistedNorm δ), u ∈ K →
      twistUnits σ δ u = u →
      ∃ w ∈ twistedCentralizer (MonoidHom.id Aˣ) (σ.twistedNorm δ), w ∈ K ∧
        u = twistUnits σ δ w * w) :
    IsTwistedCosetCondition (σ.inverseUnits : Aˣ →* Aˣ) δ (K : Set Aˣ) := by
  intro x hx
  have hθ : ∀ g ∈ K, σ.inverseUnits g ∈ K := fun g hg => hσ _ (K.inv_mem hg)
  have hy : x⁻¹ * δ * σ.inverseUnits x ∈ K := hx
  have hNy : x⁻¹ * σ.twistedNorm δ * x ∈ K := by
    rw [← AlgebraInvolution.twistedNorm_twistedConj, twistedConj_apply]
    exact K.mul_mem hy (hθ _ hy)
  obtain ⟨c, hcZ, k₀, hk₀, hxck⟩ := hK x hNy
  have hcN : Commute c (σ.twistedNorm δ) := commute_of_mem_twistedCentralizer_id hcZ
  -- `c⁻¹ δ θ(c) ∈ K`
  have hcK : c⁻¹ * δ * σ.inverseUnits c ∈ K := by
    have h : c⁻¹ * δ * σ.inverseUnits c =
        k₀ * (x⁻¹ * δ * σ.inverseUnits x) * (σ.inverseUnits k₀)⁻¹ := by
      rw [hxck, map_mul]
      group
    rw [h]
    exact K.mul_mem (K.mul_mem hk₀ hy) (K.inv_mem (hθ _ hk₀))
  -- `v = α(c) c` is an `α`-fixed element of `Z(N(δ)) ∩ K`
  have hvK : twistUnits σ δ c * c ∈ K := by
    have h : (twistUnits σ δ c * c)⁻¹ = (c⁻¹ * δ * σ.inverseUnits c) * δ⁻¹ := by
      rw [inverseUnits_twistedConj_eq]
      group
    have h' : (twistUnits σ δ c * c)⁻¹ ∈ K := by
      rw [h]
      exact K.mul_mem hcK (K.inv_mem hδ)
    simpa only [inv_inv] using K.inv_mem h'
  have hvZ : twistUnits σ δ c * c ∈ twistedCentralizer (MonoidHom.id Aˣ) (σ.twistedNorm δ) :=
    mem_twistedCentralizer_id_of_commute ((twistUnits_commute δ hcN).mul_left hcN)
  have hvfix : twistUnits σ δ (twistUnits σ δ c * c) = twistUnits σ δ c * c := by
    rw [twistUnits_mul, twistUnits_twistUnits_of_commute δ hcN]
  obtain ⟨w, -, hwK, hw⟩ := hnorm _ hvZ hvK hvfix
  -- `c w⁻¹` lies in the twisted centralizer of `δ`
  refine ⟨c * w⁻¹, ?_, w * k₀, K.mul_mem hwK hk₀, by rw [hxck]; group⟩
  rw [mem_twistedCentralizer]
  change (c * w⁻¹)⁻¹ * δ * σ.inverseUnits (c * w⁻¹) = δ
  rw [inverseUnits_twistedConj_eq, twistUnits_mul, twistUnits_inv]
  have h1 : (twistUnits σ δ w)⁻¹ * twistUnits σ δ c * (c * w⁻¹) = 1 := by
    calc (twistUnits σ δ w)⁻¹ * twistUnits σ δ c * (c * w⁻¹)
        = (twistUnits σ δ w)⁻¹ * (twistUnits σ δ c * c) * w⁻¹ := by group
      _ = (twistUnits σ δ w)⁻¹ * (twistUnits σ δ w * w) * w⁻¹ := by rw [hw]
      _ = 1 := by group
  rw [h1, inv_one, one_mul]

end Correction

section Norm

variable {σ} {O : Type*} [CommRing O] [Algebra O A] {R : Subalgebra O A} {δ : Aˣ}

/-- `x ↦ δ σ(x) δ⁻¹` reverses products. -/
theorem twistLinear_mul (x y : A) :
    σ.twistLinear δ (x * y) = σ.twistLinear δ y * σ.twistLinear δ x := by
  simp only [AlgebraInvolution.twistLinear_apply, AlgebraInvolution.apply_mul, mul_assoc,
    Units.inv_mul_cancel_left]

/-- On elements commuting with the twisted norm, `x ↦ δ σ(x) δ⁻¹` is an involution. -/
theorem twistLinear_twistLinear_of_commute {x : A}
    (hx : Commute x ((σ.twistedNorm δ : Aˣ) : A)) :
    σ.twistLinear δ (σ.twistLinear δ x) = x :=
  congrArg Subtype.val
    ((σ.normCentralizerInvolution δ).apply_apply ⟨x, (σ.mem_normCentralizer_iff δ x).2 hx⟩)

/-- `x ↦ δ σ(x) δ⁻¹` preserves the elements commuting with the twisted norm. -/
theorem twistLinear_commute {x : A} (hx : Commute x ((σ.twistedNorm δ : Aˣ) : A)) :
    Commute (σ.twistLinear δ x) ((σ.twistedNorm δ : Aˣ) : A) :=
  (σ.mem_normCentralizer_iff δ _).1
    ((σ.normCentralizerInvolution δ) ⟨x, (σ.mem_normCentralizer_iff δ x).2 hx⟩).2

/-- If `σ(τ)` commutes with `δ`, for instance if `τ` is central, then `δ σ(τ) δ⁻¹ = σ(τ)`. -/
theorem twistLinear_eq_apply_of_commute {τ : A} (h : Commute (δ : A) (σ τ)) :
    σ.twistLinear δ τ = σ τ := by
  rw [AlgebraInvolution.twistLinear_apply, h.eq, mul_assoc, Units.mul_inv, mul_one]

/-- If `σ` preserves `R` and `δ, δ⁻¹ ∈ R`, the map `x ↦ δ σ(x) δ⁻¹` preserves `R ∩ Z(N(δ))`. -/
theorem twistLinear_mem_subalgebraCentralizer (hσR : ∀ x ∈ R, σ x ∈ R)
    (hδ : δ ∈ subalgebraUnits R) {x : A}
    (hx : x ∈ subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)) :
    σ.twistLinear δ x ∈ subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A) := by
  obtain ⟨hxR, hxN⟩ := mem_subalgebraCentralizer.1 hx
  refine mem_subalgebraCentralizer.2 ⟨?_, (twistLinear_commute hxN.symm).eq.symm⟩
  rw [AlgebraInvolution.twistLinear_apply]
  exact R.mul_mem (R.mul_mem hδ.1 (hσR x hxR)) hδ.2

/-- `x ↦ δ σ(x) δ⁻¹` on `R ∩ Z(N(δ))`, a ring automorphism when `R ∩ Z(N(δ))` is
commutative. -/
def twistSubalgebraCentralizerInvolution
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute ((σ.twistedNorm δ : Aˣ) : A) x →
      Commute ((σ.twistedNorm δ : Aˣ) : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (hδ : δ ∈ subalgebraUnits R) :
    subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A) ≃+*
      subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A) where
  toFun x := ⟨σ.twistLinear δ x, twistLinear_mem_subalgebraCentralizer hσR hδ x.2⟩
  invFun x := ⟨σ.twistLinear δ x, twistLinear_mem_subalgebraCentralizer hσR hδ x.2⟩
  left_inv x := Subtype.ext
    (twistLinear_twistLinear_of_commute (mem_subalgebraCentralizer.1 x.2).2.symm)
  right_inv x := Subtype.ext
    (twistLinear_twistLinear_of_commute (mem_subalgebraCentralizer.1 x.2).2.symm)
  map_mul' x y := Subtype.ext <| by
    change σ.twistLinear δ ((x : A) * y) = σ.twistLinear δ x * σ.twistLinear δ y
    rw [twistLinear_mul]
    have hx := mem_subalgebraCentralizer.1 (twistLinear_mem_subalgebraCentralizer hσR hδ x.2)
    have hy := mem_subalgebraCentralizer.1 (twistLinear_mem_subalgebraCentralizer hσR hδ y.2)
    exact (hcomm _ hy.1 _ hx.1 hy.2 hx.2).eq
  map_add' x y := Subtype.ext (map_add (σ.twistLinear δ) x.val y.val)

theorem twistSubalgebraCentralizerInvolution_apply
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute ((σ.twistedNorm δ : Aˣ) : A) x →
      Commute ((σ.twistedNorm δ : Aˣ) : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (hδ : δ ∈ subalgebraUnits R)
    (x : subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)) :
    (twistSubalgebraCentralizerInvolution hcomm hσR hδ x : A) = σ.twistLinear δ x :=
  rfl

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite (ResidueField O)] [Module.Finite O R]

/-- **Twisted norms in the integral centralizer of the norm.** Let `O` be a complete noetherian
local ring with finite residue field, `R` a finite `O`-subalgebra of `A` preserved by `σ`,
`δ ∈ R^×` such that elements of `R` commuting with `N(δ)` commute with each other, `c` a ring
automorphism of `O` with `σ(a · 1) = c(a) · 1`, and `τ ∈ R ∩ Z(N(δ))` with `τ - α(τ)` invertible
in `R`, where `α(x) = δ σ(x) δ⁻¹`. Then every `α`-fixed unit of `R ∩ Z(N(δ))` is `α(w) w` for a
unit `w` of `R ∩ Z(N(δ))`. -/
theorem isUnitNormSurjective_twistSubalgebraCentralizer (hδ : δ ∈ subalgebraUnits R)
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute ((σ.twistedNorm δ : Aˣ) : A) x →
      Commute ((σ.twistedNorm δ : Aˣ) : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)) (hd : d ∈ R)
    (hτd : (τ - σ.twistLinear δ τ) * d = 1) (hdτ : d * (τ - σ.twistLinear δ τ) = 1) :
    letI := subalgebraCentralizerCommRing R ((σ.twistedNorm δ : Aˣ) : A) hcomm
    IsUnitNormSurjective (twistSubalgebraCentralizerInvolution hcomm hσR hδ) := by
  let _ := subalgebraCentralizerCommRing R ((σ.twistedNorm δ : Aˣ) : A) hcomm
  have := moduleFinite_subalgebraCentralizer (R := R) ((σ.twistedNorm δ : Aˣ) : A)
  set s := twistSubalgebraCentralizerInvolution hcomm hσR hδ
  have hsc : ∀ a : O, s (algebraMap O _ a) = algebraMap O _ (c a) := fun a => Subtype.ext <| by
    change σ.twistLinear δ (algebraMap O A a) = algebraMap O A (c a)
    rw [AlgebraInvolution.twistLinear_apply, hc, ← Algebra.commutes, mul_assoc, Units.mul_inv,
      mul_one]
  -- `d` commutes with `N(δ)`
  have hατ := mem_subalgebraCentralizer.1 (twistLinear_mem_subalgebraCentralizer hσR hδ hτ)
  have ha : ((σ.twistedNorm δ : Aˣ) : A) * (τ - σ.twistLinear δ τ) =
      (τ - σ.twistLinear δ τ) * (σ.twistedNorm δ : Aˣ) := by
    rw [mul_sub, sub_mul, (mem_subalgebraCentralizer.1 hτ).2, hατ.2]
  have hdN : ((σ.twistedNorm δ : Aˣ) : A) * d = d * (σ.twistedNorm δ : Aˣ) := by
    calc ((σ.twistedNorm δ : Aˣ) : A) * d
        = d * (τ - σ.twistLinear δ τ) * (σ.twistedNorm δ : Aˣ) * d := by rw [hdτ, one_mul]
      _ = d * ((τ - σ.twistLinear δ τ) * (σ.twistedNorm δ : Aˣ)) * d := by
          simp only [mul_assoc]
      _ = d * ((σ.twistedNorm δ : Aˣ) * (τ - σ.twistLinear δ τ)) * d := by rw [ha]
      _ = d * (σ.twistedNorm δ : Aˣ) * ((τ - σ.twistLinear δ τ) * d) := by
          simp only [mul_assoc]
      _ = d * (σ.twistedNorm δ : Aˣ) := by rw [hτd, mul_one]
  let τB : subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A) := ⟨τ, hτ⟩
  let dB : subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A) :=
    ⟨d, mem_subalgebraCentralizer.2 ⟨hd, hdN⟩⟩
  refine isUnitNormSurjective_of_moduleFinite (O := O) s
    (fun x => Subtype.ext
      (twistLinear_twistLinear_of_commute (mem_subalgebraCentralizer.1 x.2).2.symm)) ?_
    (τ := τB) ?_
  · refine map_mem_map_of_map_algebraMap_mem s fun a ha => ?_
    rw [hsc]
    apply algebraMap_mem_extendedMaximalIdeal
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    rwa [isUnit_map_iff]
  · exact ⟨⟨τB - s τB, dB, Subtype.ext hτd, Subtype.ext hdτ⟩, rfl⟩

/-- **The twisted norm condition on `Z(N(δ)) ∩ R^×`.** Under the hypotheses of
`isUnitNormSurjective_twistSubalgebraCentralizer`, every `u ∈ Z(N(δ))` with `u, u⁻¹ ∈ R` and
`δ σ(u) δ⁻¹ = u` is `δ σ(w) δ⁻¹ w` for some `w ∈ Z(N(δ))` with `w, w⁻¹ ∈ R`. -/
theorem exists_twistNorm_of_mem_subalgebraUnits (hδ : δ ∈ subalgebraUnits R)
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute ((σ.twistedNorm δ : Aˣ) : A) x →
      Commute ((σ.twistedNorm δ : Aˣ) : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)) (hd : d ∈ R)
    (hτd : (τ - σ.twistLinear δ τ) * d = 1) (hdτ : d * (τ - σ.twistLinear δ τ) = 1) :
    ∀ u ∈ twistedCentralizer (MonoidHom.id Aˣ) (σ.twistedNorm δ), u ∈ subalgebraUnits R →
      twistUnits σ δ u = u →
      ∃ w ∈ twistedCentralizer (MonoidHom.id Aˣ) (σ.twistedNorm δ), w ∈ subalgebraUnits R ∧
        u = twistUnits σ δ w * w := by
  intro u huZ huK hfix
  let _ := subalgebraCentralizerCommRing R ((σ.twistedNorm δ : Aˣ) : A) hcomm
  have huB : (u : A) ∈ subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A) :=
    mem_subalgebraCentralizer.2 ⟨huK.1, val_mul_eq_of_mem_twistedCentralizer huZ⟩
  have huB' : ((u⁻¹ : Aˣ) : A) ∈ subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A) :=
    mem_subalgebraCentralizer.2 ⟨huK.2, val_mul_eq_of_mem_twistedCentralizer (inv_mem huZ)⟩
  let uB : (subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A))ˣ :=
    ⟨⟨u, huB⟩, ⟨_, huB'⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  obtain ⟨w, hw⟩ := isUnitNormSurjective_twistSubalgebraCentralizer hδ hcomm hσR c hc hτ hd hτd
    hdτ uB (Subtype.ext (congrArg Units.val hfix))
  let w' : Aˣ :=
    ⟨((w : subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)) : A),
      (((w⁻¹ : (subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A))ˣ) :
        subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)) : A),
      congrArg Subtype.val w.mul_inv, congrArg Subtype.val w.inv_mul⟩
  have hwN : σ.twistedNorm δ * w' = w' * σ.twistedNorm δ :=
    Units.ext (mem_subalgebraCentralizer.1
      (w : subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)).2).2
  refine ⟨w', ?_, ⟨(mem_subalgebraCentralizer.1
      (w : subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)).2).1,
    (mem_subalgebraCentralizer.1 ((w⁻¹ : (subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A))ˣ) :
      subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)).2).1⟩,
    Units.ext (congrArg Subtype.val hw)⟩
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, hwN, ← mul_assoc, inv_mul_cancel,
    one_mul]

/-- **The integral twisted coset condition for `x ↦ σ(x)⁻¹`.** Let `O` be a complete noetherian
local ring with finite residue field, `R` a finite `O`-subalgebra of `A` preserved by `σ`, and
`δ ∈ R^×` such that elements of `R` commuting with `N(δ) = δ σ(δ)⁻¹` commute with each other.
Suppose that every `x ∈ Aˣ` with `x⁻¹ N(δ) x ∈ R^×` lies in `Z(N(δ)) R^×`, that
`σ(a · 1) = c(a) · 1` for a ring automorphism `c` of `O`, and that some `τ ∈ R ∩ Z(N(δ))` has
`τ - δ σ(τ) δ⁻¹` invertible in `R`. Then every `x ∈ Aˣ` with `x⁻¹ δ σ(x)⁻¹ ∈ R^×` is `c' k` with
`c'` in the twisted centralizer of `δ` and `k ∈ R^×`. -/
theorem isTwistedCosetCondition_inverseUnits_subalgebraUnits (hδ : δ ∈ subalgebraUnits R)
    (hK : IsTwistedCosetCondition (MonoidHom.id Aˣ) (σ.twistedNorm δ)
      (subalgebraUnits R : Set Aˣ))
    (hcomm : ∀ x ∈ R, ∀ y ∈ R, Commute ((σ.twistedNorm δ : Aˣ) : A) x →
      Commute ((σ.twistedNorm δ : Aˣ) : A) y → Commute x y)
    (hσR : ∀ x ∈ R, σ x ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ subalgebraCentralizer R ((σ.twistedNorm δ : Aˣ) : A)) (hd : d ∈ R)
    (hτd : (τ - σ.twistLinear δ τ) * d = 1) (hdτ : d * (τ - σ.twistLinear δ τ) = 1) :
    IsTwistedCosetCondition (σ.inverseUnits : Aˣ →* Aˣ) δ (subalgebraUnits R : Set Aˣ) :=
  isTwistedCosetCondition_inverseUnits_of_units hδ hK (fun _ hg => ⟨hσR _ hg.1, hσR _ hg.2⟩)
    (exists_twistNorm_of_mem_subalgebraUnits hδ hcomm hσR c hc hτ hd hτd hdτ)

end Norm

end Langlands.TraceFormula

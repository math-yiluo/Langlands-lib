import Langlands.Stabilization.TwistedElliptic.SpecialFactorGeometry

/-! # Comparing defects with a twist on both sides -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

set_option backward.isDefEq.respectTransparency false

namespace FactorChange

/-- Cancel the old equation from the translated equation before removing
conjugation by the final torus point. -/
theorem compare {C : Type*} [Group C] (A B U : Monoid.End C)
    {a J D p K m W Y D' : C} (hB : Function.Injective B)
    (hp : p = a * J * D) (hD : ∀ g, A (U g) = D * B g * D⁻¹)
    (hK : U K = K * m) (hm : A m = m)
    (he : B ((m * D)⁻¹ * D') = (m * D)⁻¹ * D')
    (hp' : p * B Y = a * A K * ((A K)⁻¹ * (J * A (U W)) * A K) * D') :
    (m * D)⁻¹ * D' = (W * K)⁻¹ * Y := by
  have hk : A K = D * B K * D⁻¹ * m⁻¹ := by
    rw [← hD, hK, map_mul, hm, mul_inv_cancel_right]
  have h : p * B (W * K) * ((m * D)⁻¹ * D') = p * B Y := by
    rw [hp', hp, hD W, hk, map_mul B]
    group
  rw [mul_assoc p] at h
  apply hB
  rw [he, map_mul, map_inv, eq_inv_mul_iff_mul_eq]
  exact mul_left_cancel h

end FactorChange

namespace LiftedConjugation.IsAction

variable {F : Type u} [Field F] [NumberField F]
    {C H : GroupScheme (Spec (CommRingCat.of F))} {ρ : C ⟶ H} {Z : SubgroupFunctor H}
    {T : Subgroup (WidePoints H)} (L : LiftedConjugation.IsAction ρ Z T)
    {C' : Type*} [Group C'] (E : WidePoints C ≃* C')

theorem push_injective (b : WidePoints H) (hb : b ∈ T) : Function.Injective (L.push E b hb) := by
  have hi (g : WidePoints C) : L.act b⁻¹ (inv_mem hb) (L.act b hb g) = g := by
    have h1 : wideMap ρ 1 ∈ T := by rw [map_one]; exact one_mem _
    rw [L.comp, L.congr (hb := mul_mem (inv_mem hb) hb) (hb' := h1)
      (by rw [map_one, inv_mul_cancel]), L.inner, one_mul, inv_one, mul_one]
  intro x y h
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  rw [L.push_apply, L.push_apply] at h
  have he := congrArg (L.act b⁻¹ (inv_mem hb)) (E.injective h)
  rw [hi, hi] at he
  exact congrArg E he

set_option maxHeartbeats 800000 in
/-- If the two translated factors and their Galois translates are geometric,
the remaining difference between the defects is geometric as well. -/
theorem compare_defects {a t v : WidePoints H} (σ : Gal F) (ha : a ∈ T)
    (ht : action H σ t ∈ T) (ht₀ : t ∈ T) (hv : v ∈ T)
    {x k p d : WidePoints C} (hp : p = k * L.act a ha (action C σ x) * d)
    (hD : ∀ g, L.push E a ha (L.push E (action H σ t) ht g) =
      E d * L.push E v hv g * (E d)⁻¹)
    (Φ : Monoid.End C') (K Y Y' m d' : C')
    (hΦ : ∀ g, Φ (E g) = (L.push E a ha K)⁻¹ * E (L.act a ha (action C σ g)) * L.push E a ha K)
    (hK : L.push E (action H σ t) ht K = K * m)
    (hm : L.push E a ha m = m)
    (he : L.push E v hv ((m * E d)⁻¹ * d') = (m * E d)⁻¹ * d')
    (hp' : E p * L.push E v hv Y' = E k * L.push E a ha K * Φ (E x * L.push E t ht₀ Y) * d')
    (S : Subgroup C') (hc : ∀ g, E g ∈ S ↔ g ∈ (diagonal C).range)
    (hk : K ∈ S) (hy : Y ∈ S) (hy' : Y' ∈ S) : (m * E d)⁻¹ * d' ∈ S := by
  obtain ⟨y, rfl⟩ := E.surjective Y
  have hw : E (action C σ y) ∈ S := by
    obtain ⟨g, rfl⟩ := (hc y).mp hy
    rw [action_diagonal_smul]
    exact (hc _).mpr ⟨_, rfl⟩
  rw [L.push_apply, ← map_mul E, hΦ, map_mul (action C σ), L.gal σ t ht₀ ht,
    map_mul (L.act a ha), map_mul E] at hp'
  have h := FactorChange.compare _ _ _ (L.push_injective E v hv)
    (by rw [hp, map_mul, map_mul]) hD hK hm he
    (W := E (action C σ y)) (a := E k) (p := E p) (J := E (L.act a ha (action C σ x)))
    (Y := Y') (by rw [L.push_apply, L.push_apply]; exact hp')
  rw [h]
  exact mul_mem (inv_mem (mul_mem hw hk)) hy'

end LiftedConjugation.IsAction

end Langlands.Stabilization.TwistedElliptic

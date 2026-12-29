import Langlands.Stabilization.TwistedElliptic.ConeFiniteness
import Langlands.Stabilization.TwistedElliptic.TateBijective

/-! # Finiteness from uniform bounds at finite Galois levels

A finite collection of locally constant cochains, including primitives of multiples of
2-cocycles, can be studied at one common finite Galois level.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped NumberField TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme CoeffComplex
open Langlands.Tate (IntegralScalar)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))

namespace ClassBounds

abbrev Level (F : Type u) [Field F] := FiniteGaloisIntermediateField F (AlgebraicClosure F)

abbrev res (L : Level F) : Gal F →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L

omit [NumberField F] in
theorem res_surjective (L : Level F) : Function.Surjective (res L) :=
  AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) (E := AlgebraicClosure F)

/-- An equivariant embedding whose image contains all the adelic classes at `L`. -/
structure Model (L : Level F) where
  V : Rep.{u} IntegralScalar.{u} (L ≃ₐ[F] L)
  Φ : V.V →+ Additive (Classes U)
  inj : Function.Injective Φ
  act : ∀ σ v, Φ (V.ρ (res L σ) v) = Additive.ofMul (classAction U σ (Φ v).toMul)
  cover : ∀ p, Additive.ofMul (levelClass U L p) ∈ Φ.range

variable [IsAffine U.toGrp.X.left] [LocallyOfFiniteType U.toGrp.X.hom]

private theorem eventually_range {ι : Type u} (f : ι → Classes U) (hf : (Set.range f).Finite) :
    ∀ᶠ L : Level F in atTop, ∀ i, f i ∈ (levelClass U L).range := by
  classical
  obtain ⟨L, -, h⟩ := exists_levelClass_finset U ⊥ hf.toFinset
  filter_upwards [eventually_ge_atTop L] with E hLE i
  obtain ⟨p, hp⟩ := h (f i) (hf.mem_toFinset.mpr ⟨i, rfl⟩)
  exact ⟨_, (levelClass_inclusion U (E := L.toIntermediateField)
    (E' := E.toIntermediateField) hLE p).trans hp⟩

private theorem eventually_one (b : Gal F → Classes U) (hb : IsLocallyConstant b) :
    ∀ᶠ L : Level F in atTop, ∀ M : Model U L, ∃ w : (L ≃ₐ[F] L) → M.V,
      ∀ σ, M.Φ (w (res L σ)) = Additive.ofMul (b σ) := by
  obtain ⟨L₁, h₁⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F
    (AlgebraicClosure F) hb
  filter_upwards [eventually_ge_atTop L₁, eventually_range U b hb.range_finite] with L hL h M
  choose s hs using res_surjective L
  have hv : ∀ g, Additive.ofMul (b (s g)) ∈ M.Φ.range := by
    intro g
    obtain ⟨p, hp⟩ := h (s g)
    rw [← hp]
    exact M.cover p
  choose w hw using hv
  refine ⟨w, fun σ => (hw _).trans (congrArg Additive.ofMul ?_)⟩
  exact eq_of_restrictNormalHom_eq L₁.toIntermediateField L.toIntermediateField hL h₁ (hs _)

private theorem eventually_two (a : Gal F × Gal F → Classes U) (ha : IsLocallyConstant a) :
    ∀ᶠ L : Level F in atTop, ∀ M : Model U L, ∃ w : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → M.V,
      ∀ σ τ, M.Φ (w (res L σ, res L τ)) = Additive.ofMul (a (σ, τ)) := by
  obtain ⟨L₁, h₁⟩ := Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂ F
    (AlgebraicClosure F) ha
  filter_upwards [eventually_ge_atTop L₁, eventually_range U a ha.range_finite] with L hL h M
  choose s hs using res_surjective L
  have hv : ∀ p : (L ≃ₐ[F] L) × (L ≃ₐ[F] L), Additive.ofMul (a (s p.1, s p.2)) ∈ M.Φ.range := by
    intro p
    obtain ⟨q, hq⟩ := h (s p.1, s p.2)
    rw [← hq]
    exact M.cover q
  choose w hw using hv
  refine ⟨w, fun σ τ => (hw _).trans (congrArg Additive.ofMul ?_)⟩
  have hle : L₁.toIntermediateField ≤ L.toIntermediateField := hL
  exact GaloisCohomology.Local.eq_of_restrictNormal_eq h₁ L.toIntermediateField
    (IntermediateField.fixingSubgroup_le hle) (hs _) (hs _)

private theorem lift_one (c : (degreeOne (classAction U)).cycles) :
    ∀ᶠ L : Level F in atTop, ∀ M : Model U L, ∃ w : groupCohomology.cocycles₁ M.V,
      ∀ σ, M.Φ (w (res L σ)) = Additive.ofMul (c.val.2.1 σ) := by
  filter_upwards [eventually_one U c.val.2.1 c.property.2.1] with L h M
  obtain ⟨w, hw⟩ := h M
  refine ⟨⟨w, ?_⟩, hw⟩
  rw [groupCohomology.mem_cocycles₁_iff]
  intro g h
  have hs := res_surjective L
  obtain ⟨σ, rfl⟩ := hs g
  obtain ⟨τ, rfl⟩ := hs h
  apply M.inj
  rw [← map_mul, hw, map_add, M.act, hw, hw, toMul_ofMul, ← ofMul_mul]
  have hc : classAction U σ (c.val.2.1 τ) * c.val.2.1 σ = 1 * c.val.2.1 (σ * τ) :=
    c.property.2.2.2.1 σ τ
  rw [hc, one_mul]

private theorem lift_two (c : (degreeTwo (classAction U)).cycles) (n : ℕ)
    (hn : (degreeTwo (classAction U)).classOf c ^ n = 1) :
    ∀ᶠ L : Level F in atTop, ∀ M : Model U L, ∃ w : groupCohomology.cocycles₂ M.V,
      n • groupCohomology.H2π M.V w = 0 ∧
      ∀ σ τ, M.Φ (w (res L σ, res L τ)) = Additive.ofMul (c.val.1 (σ, τ)) := by
  rw [← map_pow] at hn
  change (QuotientGroup.mk _ : H2 (classAction U)) = 1 at hn
  rw [QuotientGroup.eq_one_iff] at hn
  obtain ⟨⟨b, _z⟩, hb⟩ := hn
  filter_upwards [eventually_two U c.val.1 c.property.1,
    eventually_one U b b.isLocallyConstant] with L ha h M
  obtain ⟨w, hw⟩ := ha M
  obtain ⟨v, hv⟩ := h M
  have hs := res_surjective L
  have hwc : w ∈ groupCohomology.cocycles₂ M.V := by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro g h j
    obtain ⟨σ, rfl⟩ := hs g
    obtain ⟨τ, rfl⟩ := hs h
    obtain ⟨υ, rfl⟩ := hs j
    apply M.inj
    rw [← map_mul, ← map_mul, map_add, map_add, M.act, hw, hw, hw, hw, toMul_ofMul,
      ← ofMul_mul, ← ofMul_mul]
    exact congrArg Additive.ofMul (c.property.2.2.1 σ τ υ).symm
  refine ⟨⟨w, hwc⟩, ?_, hw⟩
  rw [← map_nsmul, groupCohomology.H2π_eq_zero_iff]
  refine ⟨v, funext ?_⟩
  rintro ⟨g, j⟩
  obtain ⟨σ, rfl⟩ := hs g
  obtain ⟨τ, rfl⟩ := hs j
  change M.V.ρ (res L σ) (v (res L τ)) - v (res L σ * res L τ) + v (res L σ) =
    n • w (res L σ, res L τ)
  have hb' : classAction U σ (b τ) * b σ / b (σ * τ) = c.val.1 (σ, τ) ^ n :=
    congrFun (congrArg Prod.fst hb) (σ, τ)
  apply M.inj
  rw [← map_mul, map_add, map_sub, map_nsmul, M.act, hv, hv, hv, hw, toMul_ofMul,
    ← ofMul_pow, ← hb', ofMul_div, ofMul_mul]
  abel

omit [IsAffine U.toGrp.X.left] [LocallyOfFiniteType U.toGrp.X.hom] in
private theorem compare_one {L : Level F} (M : Model U L)
    (c d : (degreeOne (classAction U)).cycles) (w z : groupCohomology.cocycles₁ M.V)
    (hw : ∀ σ, M.Φ (w (res L σ)) = Additive.ofMul (c.val.2.1 σ))
    (hz : ∀ σ, M.Φ (z (res L σ)) = Additive.ofMul (d.val.2.1 σ))
    (he : groupCohomology.H1π M.V w = groupCohomology.H1π M.V z) :
    (degreeOne (classAction U)).classOf c = (degreeOne (classAction U)).classOf d := by
  obtain ⟨v, hv⟩ := (groupCohomology.H1π_eq_iff z w).mp he.symm
  change QuotientGroup.mk c = QuotientGroup.mk d
  rw [QuotientGroup.eq]
  refine ⟨(1, (M.Φ v).toMul), Prod.ext (funext fun _ => rfl) (Prod.ext (funext ?_) rfl)⟩
  intro σ
  have h : M.V.ρ (res L σ) v - v = z (res L σ) - w (res L σ) := congrFun hv (res L σ)
  have h' := congrArg M.Φ h
  rw [map_sub, M.act, map_sub, hw, hz] at h'
  change 1 * classAction U σ (M.Φ v).toMul / (M.Φ v).toMul = (c.val.2.1 σ)⁻¹ * d.val.2.1 σ
  apply Additive.ofMul.injective
  rw [one_mul, ofMul_div, ofMul_toMul, h', ofMul_mul, ofMul_inv]
  abel

omit [IsAffine U.toGrp.X.left] [LocallyOfFiniteType U.toGrp.X.hom] in
private theorem compare_two {L : Level F} (M : Model U L)
    (c d : (degreeTwo (classAction U)).cycles) (w z : groupCohomology.cocycles₂ M.V)
    (hw : ∀ σ τ, M.Φ (w (res L σ, res L τ)) = Additive.ofMul (c.val.1 (σ, τ)))
    (hz : ∀ σ τ, M.Φ (z (res L σ, res L τ)) = Additive.ofMul (d.val.1 (σ, τ)))
    (he : groupCohomology.H2π M.V w = groupCohomology.H2π M.V z) :
    (degreeTwo (classAction U)).classOf c = (degreeTwo (classAction U)).classOf d := by
  obtain ⟨v, hv⟩ := (groupCohomology.H2π_eq_iff z w).mp he.symm
  let b : Gal F → Classes U := fun σ => (M.Φ (v (res L σ))).toMul
  have hb : IsLocallyConstant b := by
    apply GaloisCohomology.Local.isLocallyConstant_of_rightInvariant F (AlgebraicClosure F)
      b L.toIntermediateField
    intro σ τ hτ
    have h : res L τ = 1 := by
      rw [← MonoidHom.mem_ker, res, IntermediateField.restrictNormalHom_ker L.toIntermediateField]
      exact hτ
    simp only [b, map_mul, h, mul_one]
  change QuotientGroup.mk c = QuotientGroup.mk d
  rw [QuotientGroup.eq]
  refine ⟨(⟨b, hb⟩, 1), Prod.ext (funext ?_) (Prod.ext (funext fun _ => rfl) rfl)⟩
  rintro ⟨σ, τ⟩
  have h : M.V.ρ (res L σ) (v (res L τ)) - v (res L σ * res L τ) + v (res L σ) =
      z (res L σ, res L τ) - w (res L σ, res L τ) := congrFun hv (res L σ, res L τ)
  have h' := congrArg M.Φ h
  rw [map_add, map_sub, M.act, map_sub, hw, hz, ← map_mul] at h'
  change classAction U σ (b τ) * b σ / b (σ * τ) = (c.val.1 (σ, τ))⁻¹ * d.val.1 (σ, τ)
  apply Additive.ofMul.injective
  simp only [b, ofMul_div, ofMul_mul, ofMul_inv, ofMul_toMul]
  rw [add_sub_right_comm, h']
  abel

private theorem finite_of_bound {X : Type u} (B : ℕ)
    (h : ∀ f : Fin (B + 1) → X, Function.Injective f → False) : Finite X := by
  by_contra hinf
  have : Infinite X := not_finite_iff_infinite.mp hinf
  exact h (fun i => Infinite.natEmbedding X i.val)
    ((Infinite.natEmbedding X).injective.comp Fin.val_injective)

private theorem impossible {Y : Type u} [Finite Y] {B : ℕ} (hb : Nat.card Y ≤ B)
    (f : Fin (B + 1) → Y) (hf : Function.Injective f) : False := by
  have h := (Nat.card_le_card_of_injective f hf).trans hb
  rw [Nat.card_fin] at h
  exact Nat.not_succ_le_self B h

/-- A uniform bound for degree one at all sufficiently large levels implies finiteness
for the absolute Galois group. -/
theorem finite_one (B : ℕ) (h : ∀ᶠ L : Level F in atTop, ∃ M : Model U L,
    Finite (groupCohomology.H1 M.V) ∧ Nat.card (groupCohomology.H1 M.V) ≤ B) :
    Finite (H1 (classAction U)) := by
  apply finite_of_bound B
  intro f hf
  choose c hc using fun i => QuotientGroup.mk_surjective (f i)
  have hL := eventually_all.mpr (fun i => lift_one U (c i))
  obtain ⟨L, ⟨M, hM, hb⟩, hl⟩ := (h.and hL).exists
  choose w hw using fun i => hl i M
  apply impossible hb (fun i => groupCohomology.H1π M.V (w i))
  intro i j hij
  apply hf
  rw [← hc i, ← hc j]
  exact compare_one U M _ _ _ _ (hw i) (hw j) hij

/-- The same uniform-bound criterion in degree two on the subgroup killed by `n`. -/
theorem finite_two (B n : ℕ) (h : ∀ᶠ L : Level F in atTop, ∃ M : Model U L,
    Finite {x : groupCohomology.H2 M.V // n • x = 0} ∧
    Nat.card {x : groupCohomology.H2 M.V // n • x = 0} ≤ B) :
    Finite {x : H2 (classAction U) // x ^ n = 1} := by
  apply finite_of_bound B
  intro f hf
  choose c hc using fun i => QuotientGroup.mk_surjective (f i).val
  have hn : ∀ i, (degreeTwo (classAction U)).classOf (c i) ^ n = 1 := fun i =>
    (congrArg (· ^ n) (hc i)).trans (f i).property
  have hL := eventually_all.mpr (fun i => lift_two U (c i) n (hn i))
  obtain ⟨L, ⟨M, hM, hb⟩, hl⟩ := (h.and hL).exists
  choose w hkill hw using fun i => hl i M
  apply impossible hb (fun i => ⟨groupCohomology.H2π M.V (w i), hkill i⟩)
  intro i j hij
  apply hf
  apply Subtype.ext
  rw [← hc i, ← hc j]
  exact compare_two U M _ _ _ _ (hw i) (hw j) (congrArg Subtype.val hij)

end ClassBounds

end Langlands.Stabilization.TwistedElliptic.Adelic

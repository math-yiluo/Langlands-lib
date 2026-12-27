import Langlands.Stabilization.TwistedElliptic.PairTateTwo
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear

/-! # Exhausting locally constant adelic two-cocycles -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace AtLevel

attribute [local instance] level_numberField levelFintype

variable {F : Type} [Field F] [NumberField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)

/-- An adelic two-cochain that depends only on restriction to `E`
in each argument. -/
def Factors₂ (u : Gal F × Gal F → TorusAdeleQuotient F S) : Prop :=
  ∀ σ τ σ' τ', resE F E σ = resE F E σ' → resE F E τ = resE F E τ' → u (σ,τ) = u (σ',τ')

theorem factor_one {Y : Type*} (b : Gal F → Y) (hb : IsLocallyConstant b) :
    ∃ D : Level F, ∀ L : Level F, D.1 ≤ L.1 → ∀ σ τ, resE F L σ = resE F L τ → b σ = b τ := by
  obtain ⟨D, hD⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F (AC F) hb
  refine ⟨D, fun L hle σ τ h => ?_⟩
  have hm := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F (AC F) (E := L.1) h
  simpa using (hD σ _ (IntermediateField.fixingSubgroup_le hle hm)).symm

theorem factor_two (u : Gal F × Gal F → TorusAdeleQuotient F S) (hu : IsLocallyConstant u) :
    ∃ D : Level F, ∀ L : Level F, D.1 ≤ L.1 → Factors₂ L u := by
  obtain ⟨D, hD⟩ := Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂ F (AC F) hu
  refine ⟨D, fun L hle σ τ σ' τ' hσ hτ => ?_⟩
  have hm := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F (AC F) (E := L.1) hσ
  have hn := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F (AC F) (E := L.1) hτ
  refine Eq.trans (b := u (σ',τ)) ?_ ?_
  · simpa using (hD σ τ _ (IntermediateField.fixingSubgroup_le hle hm)).1.symm
  · simpa using (hD σ' τ _ (IntermediateField.fixingSubgroup_le hle hn)).2.symm

include hS in
/-- The cocycle equation forces the values to be fixed by the same
kernel as the arguments. No normalization at the identity is needed. -/
theorem lift_two (u : Gal F × Gal F → TorusAdeleQuotient F S) (hu : Factors₂ E u)
    (h : ∀ σ τ υ : Gal F, σ • u (τ,υ) * u (σ,τ * υ) = u (σ * τ,υ) * u (σ,τ)) :
    ∃ z : cocycles₂ (tensorRep F S E), ∀ σ τ : Gal F,
      u (σ,τ) = (evalTensor F S E hs (z (resE F E σ,resE F E τ))).toMul := by
  have hfix (σ τ n : Gal F) (hn : resE F E n = 1) : n • u (σ,τ) = u (σ,τ) := by
    have hc := h n σ τ
    have he : resE F E n = resE F E 1 := hn.trans (map_one _).symm
    rw [hu n _ 1 _ he rfl, hu n σ 1 σ he rfl,
      hu (n * σ) τ (1 * σ) τ (by rw [map_mul, map_mul, he]) rfl, ← h 1 σ τ, one_smul] at hc
    exact mul_right_cancel hc
  have hsur : Function.Surjective (resE F E) := AlgEquiv.restrictNormalHom_surjective (AC F)
  choose j hj using fun g => hsur g
  choose t ht using fun p : Gal(E/F) × Gal(E/F) => exists_evalTensor_eq F S E hs hS
    (u (j p.1,j p.2)) (hfix (j p.1) (j p.2))
  have he (σ τ : Gal F) : evalTensor F S E hs (t (resE F E σ,resE F E τ)) =
      Additive.ofMul (u (σ,τ)) := (ht _).trans (congrArg Additive.ofMul (hu _ _ _ _ (hj _) (hj _)))
  have hz : t ∈ cocycles₂ (tensorRep F S E) := by
    rw [mem_cocycles₂_def]
    intro g k l
    obtain ⟨σ, rfl⟩ := hsur g
    obtain ⟨τ, rfl⟩ := hsur k
    obtain ⟨υ, rfl⟩ := hsur l
    have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hS
    apply evalTensor_injective F S E hs
    rw [← map_mul, ← map_mul, map_sub, map_add, map_sub, evalTensor_equivariant, he, he, he, he,
      toMul_ofMul, map_zero, sub_eq_zero, sub_add_eq_add_sub, sub_eq_iff_eq_add, ← ofMul_mul,
      h, mul_comm, ofMul_mul]
  exact ⟨⟨t,hz⟩, fun σ τ => congrArg Additive.toMul (he σ τ).symm⟩

include hS in
/-- Each adelic class admits an invariant cocharacter representative
at every sufficiently large splitting level. -/
theorem twoClass_exhaust (y : (single S).H0) :
    ∃ D : Level F, ∀ L : Level F, D.1 ≤ L.1 →
      ∀ (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
        (c : RelativeIdeleCocycle F L), c.cohomologyClass = arithmeticClasses F L →
        ∃ (s : latRep F S L) (hi : ∀ g, (latRep F S L).ρ g s = s), twoClass L ht c.toCocycle₂ s hi = y := by
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  let u : Gal F × Gal F → TorusAdeleQuotient F S := v.val.1
  obtain ⟨D,hD⟩ := factor_two u v.property.1
  refine ⟨D, fun L hle ht c hc => ?_⟩
  obtain ⟨z, hz⟩ := lift_two hS L ht u (hD L hle) v.property.2.2.1
  exact twoClass_of_tensor L ht c hc v z hz

include hS in
/-- Factor a locally constant primitive at the same level as its
coboundary when its arguments already factor there. -/
theorem lift_primitive (u : Gal F × Gal F → TorusAdeleQuotient F S) (hu : Factors₂ E u)
    (b : Gal F → TorusAdeleQuotient F S)
    (hb : ∀ σ τ, resE F E σ = resE F E τ → b σ = b τ)
    (hd : ∀ σ τ, σ • b τ * b σ / b (σ * τ) = u (σ,τ)) :
    ∃ t : Gal(E/F) → tensorRep F S E, ∀ σ, (evalTensor F S E hs (t (resE F E σ))).toMul = b σ := by
  have hfix (σ n : Gal F) (hn : resE F E n = 1) : n • b σ = b σ := by
    have hc := hd n σ
    have he : resE F E n = resE F E 1 := hn.trans (map_one _).symm
    rw [hu n σ 1 σ he rfl, ← hd 1 σ, one_smul, hb n 1 he,
      hb (n * σ) (1 * σ) (by rw [map_mul, map_mul, he])] at hc
    exact mul_right_cancel (div_left_inj.mp hc)
  have hsur : Function.Surjective (resE F E) := AlgEquiv.restrictNormalHom_surjective (AC F)
  choose j hj using fun g => hsur g
  choose t ht using fun g => exists_evalTensor_eq F S E hs hS (b (j g)) (hfix (j g))
  exact ⟨t, fun σ => (congrArg Additive.toMul (ht _)).trans (hb _ _ (hj _))⟩

omit [NumberField F] in
include hs in
theorem norm_descend (L : Level F) [Algebra E L] [IsScalarTower F E L]
    (s : latRep F S E) (y : latRep F S L)
    (hy : norm L y = Module.finrank E L • latInclusion F S E L s) : ∃ x, norm E x = s := by
  have hj : Function.Bijective (latInclusion F S E L) :=
    cocharacterLattice.towerExtension_bijective F E L S hs
  obtain ⟨x, rfl⟩ := hj.surjective y
  rw [norm_lat E hs L] at hy
  have : Module.IsTorsionFree ℤ (latRep F S E) := hs.torsionFree_cocharacterLattice
  have := HasUniqueDiv.of_isTorsionFree ℤ (latRep F S E)
  have hm : Module.finrank E L ≠ 0 := by
    rw [← card_ker_resL E L]
    exact Nat.card_pos.ne'
  refine ⟨x, nsmul_right_injective hm (hj.injective ?_)⟩
  rw [map_nsmul, map_nsmul, hy]

variable (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)

include hS hc in
theorem norm_of_primitive (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s)
    (u : Gal F → TorusAdeleQuotient F S) (hu : IsLocallyConstant u)
    (hd : ∀ σ τ, σ • u τ * u σ / u (σ * τ) = two E hs c.toCocycle₂ s (σ,τ)) :
    ∃ x, norm E x = s := by
  obtain ⟨D, hD⟩ := factor_one u hu
  obtain ⟨L, hle, hsL⟩ := split_larger F S hS (D ⊔ E)
  have hDL : D.1 ≤ L.1 := le_trans ((FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_left) hle
  have hEL : E.1 ≤ L.1 := le_trans ((FiniteGaloisIntermediateField.le_iff _ _).mp le_sup_right) hle
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d, hd'⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F L)
  obtain ⟨b, hb⟩ := inflation_cochain E L c d hc hd'
  let t : latRep F S L := latInclusion F S E L s
  let m := Module.finrank E L
  let v := correction₁ L hsL b t
  have hv (σ τ : Gal F) (hστ : resE F L σ = resE F L τ) : (v * u) σ = (v * u) τ := by
    simp only [Pi.mul_apply, v, correction₁, hστ, hD L hDL σ τ hστ]
  have ht : Factors₂ L (two L hsL d.toCocycle₂ (m • t)) := by
    intro σ τ σ' τ' he hf
    simp only [two, he, hf]
  have hw (σ τ : Gal F) : σ • (v * u) τ * (v * u) σ / (v * u) (σ * τ) =
      two L hsL d.toCocycle₂ (m • t) (σ,τ) := by
    have h : σ • v τ * v σ / v (σ * τ) =
        two L hsL d.toCocycle₂ (m • t) (σ,τ) / two E hs c.toCocycle₂ s (σ,τ) :=
      two_inflate E hs L hsL c d b hb s hi σ τ
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, smul_mul', mul_mul_mul_comm,
      ← div_mul_div_comm, h, hd, div_mul_cancel]
  obtain ⟨w, he⟩ := lift_primitive hS L hsL _ ht _ hv hw
  have hi' (g : Gal(L/F)) : (latRep F S L).ρ g (m • t) = m • t := by
    rw [map_nsmul, show (latRep F S L).ρ g t = t from fixed_lat E hs L s hi g]
  obtain ⟨y, hy⟩ := norm_of_tensorBoundary L hsL d hd' hS (m • t) hi' w
    (fun σ τ => by rw [he, he, he, hw])
  exact norm_descend E hs L s y hy

include hS hc in
/-- Triviality of the adelic class of an invariant cocharacter is
equivalent to the norm condition at its original level. -/
theorem twoClass_eq_one_iff (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) :
    twoClass E hs c.toCocycle₂ s hi = 1 ↔ ∃ x, norm E x = s := by
  constructor
  · intro h
    have hm := (QuotientGroup.eq_one_iff _).mp h
    change ∃ w, (single S).boundary w = (singleCycle E hs c.toCocycle₂ s hi).val at hm
    obtain ⟨⟨u, _⟩, hu⟩ := hm
    change LocallyConstant (Gal F) (TorusAdeleQuotient F S) at u
    exact norm_of_primitive hS E hs c hc s hi u u.isLocallyConstant
      (fun σ τ => congrFun (congrArg Prod.fst hu) (σ,τ))
  · rintro ⟨x,rfl⟩
    exact twoClass_norm E hs c.toCocycle₂ x

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass

import Langlands.Stabilization.TwistedElliptic.PairTateFiber

/-! # Compatibility of the Tate pair with extension of splitting fields -/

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
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (L : Level F) [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]
  (hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (htL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)

attribute [local instance] pairC

omit [NumberField F] [IsScalarTower E L (AlgebraicClosure F)] in
theorem surjective_resL : Function.Surjective (resL F E L) :=
  AlgEquiv.restrictNormalHom_surjective L

omit [NumberField F] [IsScalarTower E L (AlgebraicClosure F)] in
theorem card_ker_resL : Nat.card (resL F E L).ker = Module.finrank E L := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Gal(E/F)))
  rw [Subgroup.card_ker_mul_card_of_surjective (surjective_resL E L),
    IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
    Module.finrank_mul_finrank]

omit [NumberField F] in
include htL in
theorem post_lat (s : latRep F S E) :
    post f L (latInclusion F S E L s) = latInclusion F T E L (post f E s) := by
  apply (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) T htL).injective
  refine (TorusShaLattice.towerExtension_comp L.1 S (D := T) (Additive.ofMul f)
    (latInclusion F S E L s)).trans ?_
  refine Eq.trans ?_ (Endoscopy.Cover.towerExtension_towerExtension F E L
    (AlgebraicClosure F) T (post f E s)).symm
  refine Eq.trans ?_ (TorusShaLattice.towerExtension_comp E.1 S (D := T) (Additive.ofMul f) s).symm
  exact congrArg (fun ν => ν ≫ (CommGroupScheme.baseChange
    (algebraBaseMap F (AlgebraicClosure F))).map (Additive.ofMul f : S ⟶ T))
    (Endoscopy.Cover.towerExtension_towerExtension F E L (AlgebraicClosure F) S s)

omit [NumberField F] [IsScalarTower E L (AlgebraicClosure F)] in
include ht in
theorem norm_lat (x : latRep F T E) :
    norm L (latInclusion F T E L x) = Module.finrank E L • latInclusion F T E L (norm E x) := by
  have h := Tower.orbit_norm (resL F E L) (surjective_resL E L) (latRep F T L)
    (latInclusion F T E L x) (fun h => latInclusion F T E L ((latRep F T E).ρ h x))
    (fun g => (latInclusion_equivariant F T E L ht g x).symm)
  rw [card_ker_resL, ← map_sum] at h
  exact h

omit [NumberField F] [IsScalarTower E L (AlgebraicClosure F)] in
include hs in
theorem fixed_lat (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) (g : Gal(L/F)) :
    (latRep F S L).ρ g (latInclusion F S E L s) = latInclusion F S E L s := by
  rw [← latInclusion_equivariant F S E L hs, hi]

omit [NumberField F] in
include ht htL in
theorem post_norm_lat (s : latRep F S E) (x : latRep F T E) (hn : post f E s = norm E x) :
    post f L (Module.finrank E L • latInclusion F S E L s) = norm L (latInclusion F T E L x) := by
  rw [map_nsmul, post_lat f E L htL, hn, norm_lat E ht L]

variable (c : RelativeIdeleCocycle F E) (d : RelativeIdeleCocycle F L)
  (hc : c.cohomologyClass = arithmeticClasses F E)
  (hd : d.cohomologyClass = arithmeticClasses F L)

/-- The lower two-cocycle with values included in the upper idèle classes. -/
def lower (q : Gal(E/F) × Gal(E/F)) : classRep F L := classInclusion F E L (c.toCocycle₂ q)

omit [IsScalarTower E L (AlgebraicClosure F)] in
theorem lower_cocycle (g k : Gal(L/F)) (h : Gal(E/F)) :
    (classRep F L).ρ g (lower E L c (resL F E L k,h)) - lower E L c (resL F E L (g * k),h) +
      lower E L c (resL F E L g,resL F E L k * h) = lower E L c (resL F E L g,resL F E L k) := by
  unfold lower
  rw [← classInclusion_equivariant, map_mul, ← map_sub, ← map_add]
  exact congrArg (classInclusion F E L) (sub_eq_zero.mp
    ((mem_cocycles₂_def (A := classRep F E) c.toCocycle₂).mp c.toCocycle₂.property _ _ _))

omit [IsScalarTower E L (AlgebraicClosure F)] in
include hc hd in
theorem inflation_cochain : ∃ b : Gal(L/F) → classRep F L, ∀ g k,
    Nat.card (resL F E L).ker • d.toCocycle₂ (g,k) + b (g * k) =
      b g + (classRep F L).ρ g (b k) + lower E L c (resL F E L g,resL F E L k) := by
  obtain ⟨u, hu⟩ := arithmetic_spec.2.2.1 F E L c d hc hd
  let v : Gal(L/F) → classRep F L := fun g => Additive.ofMul (u g)
  refine ⟨fun g => -v g, fun g k => ?_⟩
  have h : lower E L c (resL F E L g,resL F E L k) + v (g * k) =
      v g + (classRep F L).ρ g (v k) + Module.finrank E L • d.toCocycle₂ (g,k) :=
    congrArg Additive.ofMul (hu g k)
  rw [card_ker_resL, map_neg, eq_sub_of_add_eq h, ← neg_add, ← add_sub_assoc,
    neg_add_cancel_left, sub_eq_add_neg]

variable (b : Gal(L/F) → classRep F L)
  (hb : ∀ g k, Nat.card (resL F E L).ker • d.toCocycle₂ (g,k) + b (g * k) =
    b g + (classRep F L).ρ g (b k) + lower E L c (resL F E L g,resL F E L k))

omit [IsScalarTower E L (AlgebraicClosure F)] in
include ht hb in
theorem inflation_tensor (x : latRep F T E) :
    ∃ w : tensorRep F T L, ∀ g : Gal(L/F),
      Tate.normZeroCochain (classRep F L) (latRep F T L) d.toCocycle₂ (latInclusion F T E L x) g + w =
        b g ⊗ₜ latInclusion F T E L (norm E x) + (tensorRep F T L).ρ g w +
          TensorProduct.map (classInclusion F E L) (latInclusion F T E L)
            (Tate.normZeroCochain (classRep F E) (latRep F T E) c.toCocycle₂ x (resL F E L g)) := by
  have hv := ModuleCat.isZero_iff_subsingleton.mp
    ((arithmetic_isTateClass F L) (resL F E L).ker).1
  obtain ⟨w, hw⟩ := Tower.cochain_change (resL F E L) (surjective_resL E L) (classRep F L)
    d.toCocycle₂ (lower E L c) b (lower_cocycle E L c) hb (latRep F T L)
    (latInclusion F T E L x) (fun h => latInclusion F T E L ((latRep F T E).ρ h x))
    (fun g => (latInclusion_equivariant F T E L ht g x).symm) hv
  refine ⟨w, fun g => ?_⟩
  rw [hw, ← map_sum]
  congr 1
  unfold Tate.normZeroCochain
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TensorProduct.map_tmul]
  rfl

omit [NumberField F] in
theorem restrict_tower (σ : Gal F) : resL F E L (resE F L σ) = resE F E σ :=
  (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E L σ).symm

include hb in
theorem two_inflate (s : latRep F S E) (hi : ∀ g, (latRep F S E).ρ g s = s) (σ τ : Gal F) :
    σ • correction₁ L hsL b (latInclusion F S E L s) τ *
      correction₁ L hsL b (latInclusion F S E L s) σ /
      correction₁ L hsL b (latInclusion F S E L s) (σ * τ) =
    two L hsL d.toCocycle₂ (Module.finrank E L • latInclusion F S E L s) (σ,τ) /
      two E hs c.toCocycle₂ s (σ,τ) := by
  rw [div_eq_div_iff_mul_eq_mul, mul_comm (σ • _)]
  simp only [two, correction₁, map_mul]
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ofMul_mul, ← evalTensor_equivariant_tmul,
    tensorRep_ρ_tmul, fixed_lat E hs L s hi, ofMul_toMul, ofMul_toMul, ofMul_toMul, ofMul_toMul,
    ← evalTensor_map F S E L hs hsL, TensorProduct.map_tmul, ← map_add, ← map_add, ← map_add,
    ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
    ← TensorProduct.add_tmul, ← card_ker_resL, hb, restrict_tower, restrict_tower]
  rfl

include hb htL in
theorem one_inflate (s : latRep F S E) (x : latRep F T E) (hn : post f E s = norm E x) :
    ∃ y : TorusAdeleQuotient F T, ∀ σ : Gal F,
      coeffMap f (correction₁ L hsL b (latInclusion F S E L s) σ) * σ • y / y =
        one L htL d.toCocycle₂ (latInclusion F T E L x) σ / one E ht c.toCocycle₂ x σ := by
  obtain ⟨w, hw⟩ := inflation_tensor E ht L c d b hb x
  refine ⟨(evalTensor F T L htL w).toMul, fun σ => ?_⟩
  have he : coeffMap f (correction₁ L hsL b (latInclusion F S E L s) σ) =
      correction₁ L htL b (post f L (latInclusion F S E L s)) σ :=
    congrArg Additive.toMul (TorusShaGaloisNatural.evalTensor_natural
      (T := S) (D := T) (Additive.ofMul f) L hsL htL
        (b (resE F L σ) ⊗ₜ latInclusion F S E L s)).symm
  rw [he, post_lat f E L htL, hn, div_eq_div_iff_mul_eq_mul]
  unfold correction₁ one
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ofMul_mul, ← evalTensor_equivariant, ofMul_toMul, ofMul_toMul,
    ofMul_toMul, ofMul_toMul, ← evalTensor_map F T E L ht htL, ← map_add, ← map_add,
    ← map_add, hw, restrict_tower]

include hc hd in
/-- Extending the target cocharacter and multiplying the extended
source by the relative degree preserves the total class. -/
theorem total_inflate (s : latRep F S E) (x : latRep F T E)
    (hi : ∀ g, (latRep F S E).ρ g s = s) (hn : post f E s = norm E x) :
    (pair f).classOf (total f L hsL htL d.toCocycle₂ (Module.finrank E L • latInclusion F S E L s)
      (latInclusion F T E L x) (fun g => by rw [map_nsmul, fixed_lat E hs L s hi])
      (post_norm_lat f E ht L htL s x hn)) =
    (pair f).classOf (total f E hs ht c.toCocycle₂ s x hi hn) := by
  obtain ⟨u, hu⟩ := inflation_cochain E L c d hc hd
  obtain ⟨y, hy⟩ := one_inflate f E ht L hsL htL c d u hu s x hn
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨(⟨correction₁ L hsL u (latInclusion F S E L s), correction₁_lc L hsL u _⟩, y),
    Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
  · exact funext fun p => two_inflate E hs L hsL c d u hu s hi p.1 p.2
  · exact funext hy

end AtLevel

end Langlands.Stabilization.TwistedElliptic.TorusClass

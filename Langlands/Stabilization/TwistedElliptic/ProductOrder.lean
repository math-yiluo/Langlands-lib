import Langlands.Stabilization.TwistedElliptic.Complementary
import Langlands.Stabilization.TwistedElliptic.ShaProduct
import Langlands.Stabilization.TwistedElliptic.HasseOrder
import Langlands.Stabilization.TwistedElliptic.UnitaryOrder
import Langlands.Stabilization.Geometric.Descent.ParameterPairing
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.Cohomology.Profinite.Dimension.Basic

/-! # Multiplicativity of the two localization orders -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular ProfiniteCohomology
open Geometric.Descent.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

theorem complementary_product {S : Scheme} (G H : GroupScheme S) :
    Complementary (fst G H ≫ lift (𝟙 G) (0 : G ⟶ H)) (snd G H ≫ lift (0 : H ⟶ G) (𝟙 H)) := by
  intro U x
  have h {B : GroupScheme S} (f : G ⊗ H ⟶ G ⊗ H) (p : G ⊗ H ⟶ B) :
      (x ≫ f.hom.hom) ≫ p.hom.hom = x ≫ (f ≫ p).hom.hom :=
    Category.assoc _ _ _
  apply (productPointsEquiv G H U).injective
  rw [map_mul]
  apply Prod.ext
  · change ((x ≫ (fst G H ≫ lift (𝟙 G) (0 : G ⟶ H)).hom.hom) ≫ (fst G H).hom.hom) *
      ((x ≫ (snd G H ≫ lift (0 : H ⟶ G) (𝟙 H)).hom.hom) ≫ (fst G H).hom.hom) =
        x ≫ (fst G H).hom.hom
    rw [h, h, Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst,
      comp_zero, Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one, mul_one]
  · change ((x ≫ (fst G H ≫ lift (𝟙 G) (0 : G ⟶ H)).hom.hom) ≫ (snd G H).hom.hom) *
      ((x ≫ (snd G H ≫ lift (0 : H ⟶ G) (𝟙 H)).hom.hom) ≫ (snd G H).hom.hom) =
        x ≫ (snd G H).hom.hom
    rw [h, h, Category.assoc, lift_snd, comp_zero, Category.assoc, lift_snd,
      Category.comp_id, Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one, one_mul]

private def splitEquiv {P X Y : Type} [AddCommGroup P] [AddCommGroup X] [AddCommGroup Y]
    (p : P →+ X) (q : P →+ Y) (i : X →+ P) (j : Y →+ P)
    (hi : Function.LeftInverse p i) (hj : Function.LeftInverse q j)
    (hs : ∀ z, i (p z) + j (q z) = z) : P ≃+ X × Y where
  toFun z := (p z, q z)
  invFun a := i a.1 + j a.2
  left_inv := hs
  right_inv := by
    rintro ⟨x, y⟩
    have h₁ : p (j y) = 0 := by
      apply hi.injective
      have h := hs (j y)
      rw [hj y] at h
      rw [map_zero]
      exact add_right_cancel (h.trans (zero_add _).symm)
    have h₂ : q (i x) = 0 := by
      apply hj.injective
      have h := hs (i x)
      rw [hi x] at h
      rw [map_zero]
      exact add_left_cancel (h.trans (add_zero _).symm)
    change (p (i x + j y), q (i x + j y)) = (x, y)
    rw [map_add, hi x, h₁, add_zero, map_add, hj y, h₂, zero_add]
  map_add' z w := Prod.ext (map_add p z w) (map_add q z w)

variable {F : Type} [Field F] [NumberField F] {P G H : GroupScheme (Spec (CommRingCat.of F))}
  (hP : IsConnectedReductive P)

local notation "K" => AlgebraicClosure F

theorem dualCentreSha_id (x : DualCentreSha hP) :
    dualCentreShaMap hP hP (𝟙 P) x = x := by
  have hi : fundamentalGroupMap F K P P hP hP (𝟙 P) = LinearMap.id :=
    ((algebraicFundamentalGroupFunctor F K).1 P hP
      (chosenChoice F P hP) (chosenChoice F P hP)).trans
        ((algebraicFundamentalGroupComparison F K P hP).2.1 (chosenChoice F P hP))
  have hc : dualCentreMap hP hP (𝟙 P) = 𝟙 _ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro y
    let z' : fundamentalGroup F P K hP →ₗ[ℤ] Additive ℂˣ := z
    exact congrArg z' (LinearMap.congr_fun hi y)
  apply Subtype.ext
  change (coeffMap (dualCentreMap hP hP (𝟙 P)) 1).hom x.val = x.val
  rw [hc, coeffMap_id]
  rfl

theorem Complementary.sha_add {f g : P ⟶ P} (h : Complementary f g)
    (x : DualCentreSha hP) :
    dualCentreShaMap hP hP f x + dualCentreShaMap hP hP g x = x := by
  have hc : dualCentreMap hP hP f + dualCentreMap hP hP g = 𝟙 _ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro y
    let z' : fundamentalGroup F P K hP →ₗ[ℤ] Additive ℂˣ := z
    change z' (fundamentalGroupMap F K P P hP hP f y) +
      z' (fundamentalGroupMap F K P P hP hP g y) = z' y
    rw [← map_add]
    exact congrArg z' (LinearMap.congr_fun (h.fundamental_add («K» := K) hP) y)
  apply Subtype.ext
  change (coeffMap (dualCentreMap hP hP f) 1 +
    coeffMap (dualCentreMap hP hP g) 1).hom x.val = x.val
  rw [← cohomologyMap_add, hc, coeffMap_id]
  rfl

variable (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
  (hGH : IsConnectedReductive (G ⊗ H))

/-- A rational isomorphism gives inverse pullbacks on localization kernels. -/
def dualCentreShaIso (e : G ≅ H) : DualCentreSha hH ≃+ DualCentreSha hG where
  toFun := dualCentreShaMap hG hH e.hom
  invFun := dualCentreShaMap hH hG e.inv
  left_inv x := by
    rw [← sha_comp hH hG _ hH, e.inv_hom_id, dualCentreSha_id]
  right_inv x := by
    rw [← sha_comp hG hH _ hG, e.hom_inv_id, dualCentreSha_id]
  map_add' := map_add (dualCentreShaMap hG hH e.hom)

theorem shaOrder_iff_of_iso (e : G ≅ H) : HasShaOrder hG ↔ HasShaOrder hH := by
  let a : NumberFieldHasseKernel F G ≃ NumberFieldHasseKernel F H :=
    ⟨NumberFieldHasseKernel.map e.hom, NumberFieldHasseKernel.map e.inv,
      hasse_map_leftInverse e.hom_inv_id, hasse_map_leftInverse e.inv_hom_id⟩
  rw [shaOrder_iff_hasseOrder, shaOrder_iff_hasseOrder, Nat.card_congr a,
    Nat.card_congr (dualCentreShaIso hG hH e).toEquiv]

/-- Restriction along the two factor inclusions, with inverse given by
adding the pullbacks along the projections. -/
def dualCentreProductEquiv : DualCentreSha hGH ≃+ DualCentreSha hG × DualCentreSha hH :=
  splitEquiv
    (dualCentreShaMap hG hGH (lift (𝟙 G) 0)) (dualCentreShaMap hH hGH (lift 0 (𝟙 H)))
    (dualCentreShaMap hGH hG (fst G H)) (dualCentreShaMap hGH hH (snd G H))
    (by
      intro x
      rw [← sha_comp hG hGH _ hG, lift_fst, dualCentreSha_id])
    (by
      intro y
      rw [← sha_comp hH hGH _ hH, lift_snd, dualCentreSha_id])
    (by
      intro z
      rw [← sha_comp hGH hG _ hGH, ← sha_comp hGH hH _ hGH]
      exact (complementary_product G H).sha_add hGH z)

theorem card_dualCentre_product :
    Nat.card (DualCentreSha hGH) = Nat.card (DualCentreSha hG) * Nat.card (DualCentreSha hH) := by
  rw [Nat.card_congr (dualCentreProductEquiv hG hH hGH).toEquiv, Nat.card_prod]

variable {hG hH}

theorem HasShaOrder.product (a : HasShaOrder hG) (b : HasShaOrder hH) :
    HasShaOrder (DirectProduct.isConnectedReductive_tensor hG hH) := by
  unfold HasShaOrder at *
  rw [ShaOne.card_product, card_dualCentre_product hG hH, a, b]

include hG hH in
theorem hasse_product (a : Subsingleton (NumberFieldHasseKernel F G))
    (b : Subsingleton (NumberFieldHasseKernel F H)) :
    Subsingleton (NumberFieldHasseKernel F (G ⊗ H)) := by
  have hp := DirectProduct.isConnectedReductive_tensor hG hH
  let := hG.smooth
  let := hG.isAffineHom
  let := hG.connectedSpace
  let := hH.smooth
  let := hH.isAffineHom
  let := hH.connectedSpace
  let := hp.smooth
  let := hp.isAffineHom
  let := hp.connectedSpace
  let e := (ShaOne.hasseEquiv (G := G ⊗ H)).symm.trans
    ((ShaOne.productEquiv G H).trans
      (Equiv.prodCongr (ShaOne.hasseEquiv (G := G)) (ShaOne.hasseEquiv (G := H))))
  exact e.injective.subsingleton

/-- The two general linear realizations may be defined over different extensions. -/
theorem shaOrder_product_of_linearSplitting
    {E L : Type} [Field E] [Field L] [Algebra F E] [Algebra F L]
    [Algebra.IsAlgebraic F E] [Algebra.IsAlgebraic F L]
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (φ : (GroupScheme.baseChange (algebraBaseMap F E)).obj G ≅
      GeneralLinear.groupScheme m (CommRingCat.of E))
    (ψ : (GroupScheme.baseChange (algebraBaseMap F L)).obj H ≅
      GeneralLinear.groupScheme n (CommRingCat.of L)) :
    HasShaOrder (DirectProduct.isConnectedReductive_tensor hG hH) ∧
      Subsingleton (NumberFieldHasseKernel F (G ⊗ H)) := by
  obtain ⟨a, ha⟩ := shaOrder_of_linearSplitting hG φ
  obtain ⟨b, hb⟩ := shaOrder_of_linearSplitting hH ψ
  exact ⟨a.product b, hasse_product (hG := hG) (hH := hH) ha hb⟩

/-- Two unitary factors for a common quadratic extension, allowing either
matrix size to be zero. -/
theorem shaOrder_signedUnitary_product
    {E : Type} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {m n : ℕ} {κ κ' : Type} [Fintype κ] [Fintype κ']
    (b : Module.Basis κ F (Matrix (Fin m) (Fin m) E))
    (d : Module.Basis κ' F (Matrix (Fin n) (Fin n) E))
    (c : E ≃ₐ[F] E) (hc : c ≠ AlgEquiv.refl) :
    HasShaOrder (DirectProduct.isConnectedReductive_tensor
      (SignedUnitary.isConnectedReductive b c hc) (SignedUnitary.isConnectedReductive d c hc)) ∧
      Subsingleton (NumberFieldHasseKernel F
        (SignedUnitary.groupScheme b c ⊗ SignedUnitary.groupScheme d c)) := by
  obtain ⟨a, ha⟩ := shaOrder_signedUnitary b c hc
  obtain ⟨a', ha'⟩ := shaOrder_signedUnitary d c hc
  exact ⟨a.product a', hasse_product (hG := SignedUnitary.isConnectedReductive b c hc)
    (hH := SignedUnitary.isConnectedReductive d c hc) ha ha'⟩

end Langlands.Stabilization.TwistedElliptic

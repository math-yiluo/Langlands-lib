import Langlands.Stabilization.TwistedElliptic.CriterionCrossedRealization
import Langlands.GroupScheme.Rational.FiniteGaloisProjectiveTwist
import Langlands.GroupScheme.Rational.PolynomialNormCentral

/-! # The inner form attached to a cochain with central defect -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GroupScheme.GaloisCocycle Global

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

omit [NumberField F] in
private theorem retract_level (E : IntermediateField F K)
    (x : Lie.AffinePoints G (E ⊗[F] F)) :
    coverMap F E K ≫ Lie.affineMap G (Algebra.TensorProduct.rid F F E).toAlgHom x =
      Lie.affineMap G (Algebra.TensorProduct.rid F F K).toAlgHom
        (Lie.affineMap G (Elliptic.levelMap E) x) := by
  change Lie.affineMap G E.val (Lie.affineMap G _ x) = _
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  have h : E.val.comp (Algebra.TensorProduct.rid F F E).toAlgHom =
      (Algebra.TensorProduct.rid F F K).toAlgHom.comp (Elliptic.levelMap E) := by
    ext
    simp [Elliptic.levelMap]
  rw [h]

/-- Locally constant geometric cochains factor through a common finite
Galois field for arguments and values. -/
theorem factor_geom [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (n : Gal F → Geom G) (hn : IsLocallyConstant n) :
    ∃ (E : FiniteGaloisIntermediateField F K) (c : (E ≃ₐ[F] E) → Lie.AffinePoints G E),
      ∀ σ : Gal F, coverMap F E K ≫ c (σ.restrictNormal E) = n σ := by
  let d := Lie.affineMap (A := K) (B := K ⊗[F] F) G Algebra.TensorProduct.includeLeft
  obtain ⟨E, w, hw⟩ := factor_cochain (G := G) (A := F) (d ∘ n) (hn.comp d)
  refine ⟨E, fun σ => Lie.affineMap G (Algebra.TensorProduct.rid F F E).toAlgHom (w σ),
    fun σ => ?_⟩
  rw [retract_level E.1, hw, Function.comp_apply]
  unfold d
  rw [← Lie.affineMap_comp]
  have h : (Algebra.TensorProduct.rid F F K).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[F] K ⊗[F] F) = AlgHom.id F K := by
    ext
    simp
  rw [h, Lie.affineMap_id]

variable (E : IntermediateField F (AlgebraicClosure F)) [Normal F E] (n : Gal F → Geom G)
  (c : (E ≃ₐ[F] E) → Lie.AffinePoints G E)
  (hc : ∀ σ : Gal F, coverMap F E (AlgebraicClosure F) ≫ c (σ.restrictNormal E) = n σ)

include hc in
private theorem finite_central (hz : ∀ σ τ, IsCentralPoint (defect n σ τ))
    (s t : E ≃ₐ[F] E) :
    (c (s * t))⁻¹ * (c s * GaloisPoint.conjugate F E G s (c t)) ∈
      (center G).carrier (GaloisCocycle.cover F E) := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Gal F, σ.restrictNormal E = s :=
    ⟨s.liftNormal K, s.restrict_liftNormal K⟩
  obtain ⟨τ, rfl⟩ : ∃ τ : Gal F, τ.restrictNormal E = t :=
    ⟨t.liftNormal K, t.restrict_liftNormal K⟩
  have he : (σ * τ).restrictNormal E = σ.restrictNormal E * τ.restrictNormal E :=
    map_mul (AlgEquiv.restrictNormalHom E) σ τ
  have : Flat (coverMap F E K).left := (fieldExtension_fpqc E K).2.1
  have : Surjective (coverMap F E K).left := (fieldExtension_fpqc E K).1
  apply mem_center_of_flat_surjective (coverMap F E K)
  have hσ : coverMap F E K ≫ GaloisPoint.conjugate F E G (σ.restrictNormal E)
      (c (τ.restrictNormal E)) = σ • n τ := by
    rw [← hc τ]
    change coverMap F E K ≫ arrow F E _ ≫ _ = arrow F K σ ≫ coverMap F E K ≫ _
    rw [← Category.assoc (arrow F K σ), arrow_coverMap, Category.assoc]
  rw [MonObj.comp_mul, GrpObj.comp_inv, ← he, hc, MonObj.comp_mul, hc, hσ]
  have hd := GroupScheme.commute_of_mem_center (hz σ τ) (n (σ * τ))⁻¹
  have h : (n (σ * τ))⁻¹ * (n σ * σ • n τ) = defect n σ τ := by
    calc
      _ = (n (σ * τ))⁻¹ * defect n σ τ * n (σ * τ) := by unfold defect; group
      _ = _ := by rw [← hd.eq]; group
  rw [h]
  exact hz σ τ

local notation "ι" => ringTestMap F
  (Algebra.TensorProduct.includeLeft : K →ₐ[F] GeomAdeles F)

private theorem sigma_cover (σ : Gal F) :
    ringTestMap F (sigma σ) ≫ (ι ≫ coverMap F E K) =
      (ι ≫ coverMap F E K) ≫ arrow F E (σ.restrictNormal E) := by
  have h : ringTestMap F (sigma σ) ≫ ι = ι ≫ arrow F K σ := by
    change ringTestMap F (sigma σ) ≫ ι = ι ≫ ringTestMap F σ.toAlgHom
    rw [← ringTestMap_comp, ← ringTestMap_comp, sigma, Algebra.TensorProduct.map_comp_includeLeft]
  rw [← Category.assoc, h, Category.assoc, arrow_coverMap, Category.assoc]

omit [Normal F E] in
private theorem diagonal_iff (e : LocalGroupIso G H (GaloisCocycle.cover F E))
    (x : WidePoints G) :
    e.toFun (ι ≫ coverMap F E K) x ∈ (diagonal H).range ↔ x ∈ (diagonal G).range := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (e.toFun (coverMap F E K)).surjective y
    refine ⟨z, (e.toFun (ι ≫ coverMap F E K)).injective ?_⟩
    exact (e.naturality ι (coverMap F E K) z).trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨e.toFun (coverMap F E K) y, (e.naturality ι (coverMap F E K) y).symm⟩

include hc in
private theorem twist_action (e : LocalGroupIso G H (GaloisCocycle.cover F E))
    (he : ∀ {Z : Over (Spec (CommRingCat.of F))} (a : Z ⟶ GaloisCocycle.cover F E)
      (s : E ≃ₐ[F] E) (g : Z ⟶ G.X),
      e.toFun (a ≫ arrow F E s) g = e.toFun a ((a ≫ c s) * g * (a ≫ c s)⁻¹))
    (σ : Gal F) (x : WidePoints G) :
    action H σ (e.toFun (ι ≫ coverMap F E K) x) =
      e.toFun (ι ≫ coverMap F E K)
        (diagonal G (n σ) * action G σ x * (diagonal G (n σ))⁻¹) := by
  change ringTestMap F (sigma σ) ≫ e.toFun (ι ≫ coverMap F E K) x = _
  rw [← e.naturality, sigma_cover, he, Category.assoc ι, hc]
  rfl

/-- The twisted coefficient action is an ordinary Galois action for a
simply connected inner form, with the diagonal subgroup preserved. -/
theorem exists_twisted_action (hG : IsSimplyConnected G)
    (hn : IsLocallyConstant n) (hz : ∀ σ τ, IsCentralPoint (defect n σ τ)) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsSimplyConnected H)
      (ψ : WidePoints G ≃* WidePoints H),
      (∀ x, ψ x ∈ (diagonal H).range ↔ x ∈ (diagonal G).range) ∧
      ∀ σ x, action H σ (ψ x) = ψ (diagonal G (n σ) * action G σ x * (diagonal G (n σ))⁻¹) := by
  have h := hG.isSemisimple.isConnectedReductive
  have : Smooth G.X.hom := h.smooth
  have : IsAffineHom G.X.hom := h.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨L, d, hd⟩ := factor_geom n hn
  obtain ⟨H, e, _, he⟩ := exists_projectiveTwist d
    (fun s t Z a g => finite_central L.1 n d hd hz s t Z a g) h.isAffineHom
  have hH : IsSimplyConnected H := (isSimplyConnected_fieldExtension_iff («K» := L) H).mp
    (IsSimplyConnected.of_iso e.toBaseChangeIso.symm (isSimplyConnectedFieldExtension F L G hG))
  exact ⟨H, hH, e.toFun (ι ≫ coverMap F L K), diagonal_iff L.1 e,
    twist_action L.1 n d hd e he⟩

end Langlands.Stabilization.TwistedElliptic.Adelic

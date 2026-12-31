import Langlands.Stabilization.TwistedElliptic.CriterionDefectRealization
import Langlands.Stabilization.TwistedElliptic.CriterionHasseChart

/-! # Realizing central defects by passage to a quasi-split inner form -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme InnerFormCochain HasseChart

set_option backward.isDefEq.respectTransparency false

private theorem defect_product {M : Type*} [Group M] (p q r a b c : M)
    (h : Commute (a * b * c⁻¹) r) :
    p * a * (q * b) * (r * c)⁻¹ = p * (a * q * a⁻¹) * r⁻¹ * (a * b * c⁻¹) := by
  rw [mul_assoc _ r⁻¹, ← h.inv_right.eq]
  group

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  (e : overClosure G ≅ overClosure H) (u : Gal F → Geom H)
  (hu : ∀ σ g, geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹)

include hu in
omit [NumberField F] in
private theorem geom_defect (n : Gal F → Geom G) (σ τ : Gal F) :
    defect (fun s => geomIso e (n s) * u s) σ τ =
      geomIso e (defect n σ τ) * defect u σ τ := by
  unfold defect
  rw [smul_mul', map_mul, map_mul, map_inv, hu]
  exact defect_product _ _ _ _ _ _ (defect_commute (geomIso e) u hu σ τ _)

include hu in
private theorem wide_defect (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (m : Gal F → WidePoints G) (σ τ : Gal F) :
    let f := fun s => wideIso e (m s) * diagonal H (u s)
    f σ * action H σ (f τ) * (f (σ * τ))⁻¹ =
      wideIso e (m σ * action G σ (m τ) * (m (σ * τ))⁻¹) * diagonal H (defect u σ τ) := by
  let q : H ⟶ H := 𝟙 H
  have : IsFinite q.hom.hom.left := inferInstanceAs (IsFinite (𝟙 H.X.left))
  have hact := wideIso_action e σ (u σ) (galConj_eq e hG hH q σ (u σ) (by
    intro x
    rw [hu, map_mul, map_mul, map_inv])) (m τ)
  have hc : IsCentralPoint (defect u σ τ) :=
    isCentralPoint_of_commute hH (defect_commute (geomIso e) u hu σ τ)
  have hc' := (center H).comp_mem (Langlands.AlgebraicGeometry.PointTopology.ringTestMap F
    (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F)) hc
  dsimp only
  rw [map_mul, action_diagonal_smul, map_mul, map_mul, map_inv, hact, defect,
    map_mul, map_mul, map_inv]
  apply defect_product
  rw [← map_inv, ← map_mul, ← map_mul]
  exact GroupScheme.commute_of_mem_center hc' _

/-- It suffices to realize geometric central defects on simply connected
quasi-split groups. The inner twisting cochain contributes its own defect
on both the adelic and the geometric side. -/
theorem realization_of_quasiSplit
    (h : ∀ {F : Type u} [Field F] [NumberField F] (H : GroupScheme (Spec (CommRingCat.of F))),
      IsSimplyConnected H → IsQuasiSplit H → ∀ z : Gal F → Gal F → Geom H,
      (∀ σ τ, IsCentralPoint (z σ τ)) → ∀ m : Gal F → WidePoints H, IsLocallyConstant m →
      (∀ σ τ, m σ * action H σ (m τ) * (m (σ * τ))⁻¹ = diagonal H (z σ τ)) →
      ∃ n : Gal F → Geom H, IsLocallyConstant n ∧ ∀ σ τ, defect n σ τ = z σ τ) :
    CentralDefectRealizationStatement.{u} := by
  intro F _ _ G hG z hz m hm hd
  have hR := hG.isSemisimple.isConnectedReductive
  obtain ⟨H, hH, e, u, hcont, hu⟩ := exists_closure_cochain hR
  have hsc : IsSimplyConnected H :=
    (isSimplyConnected_fieldExtension_iff (K := AlgebraicClosure F) H).mp
      (IsSimplyConnected.of_iso e.symm (isSimplyConnectedFieldExtension F (AlgebraicClosure F) G hG))
  let z' := fun σ τ => geomIso e (z σ τ) * defect u σ τ
  have hz' (σ τ) : IsCentralPoint (z' σ τ) := by
    apply isCentralPoint_of_commute hH.isConnectedReductive
    intro x
    obtain ⟨g, rfl⟩ := (geomIso e).surjective x
    exact ((GroupScheme.commute_of_mem_center (hz σ τ) g).map (geomIso e)).mul_left
      (defect_commute (geomIso e) u hu σ τ _)
  let m' := fun s => wideIso e (m s) * diagonal H (u s)
  have hm' : IsLocallyConstant m' := (hm.comp (wideIso e)).mul (hcont.comp (diagonal H))
  have hd' (σ τ) : m' σ * action H σ (m' τ) * (m' (σ * τ))⁻¹ = diagonal H (z' σ τ) := by
    refine (wide_defect e u hu hR hH.isConnectedReductive m σ τ).trans ?_
    rw [hd, wideIso_diagonal, ← map_mul]
  obtain ⟨n, hn, he⟩ := h H hsc hH z' hz' m' hm' hd'
  let a := fun s => (geomIso e).symm (n s * (u s)⁻¹)
  refine ⟨a, (hn.mul hcont.inv).comp (geomIso e).symm, fun σ τ => ?_⟩
  have ha : (fun s => geomIso e (a s) * u s) = n := by
    funext s
    simp only [a, MulEquiv.apply_symm_apply, inv_mul_cancel_right]
  have hab := geom_defect e u hu a σ τ
  rw [ha, he] at hab
  exact (geomIso e).injective (mul_right_cancel hab.symm)

end Langlands.Stabilization.TwistedElliptic.Adelic

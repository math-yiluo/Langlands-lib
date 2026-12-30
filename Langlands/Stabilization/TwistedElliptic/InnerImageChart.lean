import Langlands.Stabilization.TwistedElliptic.InnerImageCorrection
import Langlands.Stabilization.TwistedElliptic.CriterionInnerHasse
import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof

/-! # Transport of the cocycle correction through the inner chart -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.InnerImage

open GroupScheme Adelic GaloisH1 TorusResolution HasseChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {U : Gal F → Geom R.CG}

private theorem conj_eq {A : Type*} [Group A] {u v : A}
    (hc : ∀ x, Commute (u * v⁻¹) x) (x : A) : u * x * u⁻¹ = v * x * v⁻¹ := by
  calc
    _ = (u * v⁻¹) * (v * x * v⁻¹) * (u * v⁻¹)⁻¹ := by group
    _ = _ := by rw [(hc _).eq, mul_inv_cancel_right]

theorem compare_conjugators (H : R.InnerLaws D) (hU : R.IsInnerLift D U) (σ : Gal F)
    (x : WidePoints L.group) :
    diagonal L.group (D.u σ) * x * (diagonal L.group (D.u σ))⁻¹ =
      wideMap (R.πG ≫ R.dG) (diagonal R.CG (U σ)) * x *
        (wideMap (R.πG ≫ R.dG) (diagonal R.CG (U σ)))⁻¹ := by
  apply conj_eq
  rw [InnerAbCore.wideMap_diagonal, ← map_inv, ← map_mul]
  exact H.diag_central_L _ (hU.2 σ)

private theorem twisted_action {J C : GroupScheme (Spec (CommRingCat.of F))}
    {i : J ⟶ G} {r : C ⟶ J} (hr : IsSimplyConnectedDerivedCover i r)
    (e : overClosure C ≅ overClosure R.CG)
    (he : e.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map (R.πG ≫ R.dG) =
      (GroupScheme.baseChange (toAlgebraicClosure F)).map (r ≫ i) ≫ D.groupIso.hom)
    (hU : R.IsInnerLift D U) (σ : Gal F) (v : WidePoints C) :
    wideIso e (action C σ v) = diagonal R.CG (U σ) * action R.CG σ (wideIso e v) *
      (diagonal R.CG (U σ))⁻¹ := by
  have : IsFinite R.πG.hom.hom.left := R.coverG.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion R.dG.hom.hom.left := R.coverG.isDerivedSubgroup.1
  have : IsFinite (R.πG ≫ R.dG).hom.hom.left := by
    change IsFinite (R.πG.hom.hom.left ≫ R.dG.hom.hom.left)
    infer_instance
  apply wideIso_action
  apply galConj_eq e hr.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    R.coverG.isConnectedReductive (R.πG ≫ R.dG)
  intro x
  rw [onPoints_smul, InnerComparison.square he, InnerComparison.square he,
    onPoints_smul, D.group_descent]
  exact conj_eq (InnerFormTransport.commute_of_isCentralPoint (hU.2 σ)) _

private theorem chart_correction (hU : R.IsInnerLift D U)
    (m : Gal F → WidePoints R.CG) (hm : IsLocallyConstant m)
    (hcross : ∀ σ τ, m (σ * τ) = m σ * (diagonal R.CG (U σ) * action R.CG σ (m τ) *
      (diagonal R.CG (U σ))⁻¹))
    (t : WidePoints L.group) (ht : ∀ σ, wideMap (R.πG ≫ R.dG) (m σ) =
      t * diagonal L.group (D.u σ) * (action L.group σ t)⁻¹ * (diagonal L.group (D.u σ))⁻¹) :
    ∃ (V : WidePoints R.CG) (a : Geom L.group) (g : Global.AdelicGroupPoints F G),
      wideMap (R.πG ≫ R.dG) V * t = diagonal L.group a * D.linearPart g ∧
      ∀ σ, V * m σ * (diagonal R.CG (U σ) * action R.CG σ V * (diagonal R.CG (U σ))⁻¹)⁻¹ ∈
        (diagonal R.CG).range := by
  obtain ⟨J, C, i, r, hr⟩ := simplyConnectedDerivedCoverExistence F G D.reductive_of_chart
  obtain ⟨e, he⟩ := lift_iso hr R.coverG D.groupIso
  have hact := twisted_action hr e he hU
  have hsquare (v : WidePoints C) :
      wideMap (R.πG ≫ R.dG) (wideIso e v) = D.psiAdelic (wideMap (r ≫ i) v) := by
    change wideMap _ (atWide e.hom v) = atWide D.groupIso.hom (wideMap _ v)
    rw [← atWide_baseChange, ← atWide_comp, he, atWide_comp, atWide_baseChange]
  let n := (wideIso e).symm ∘ m
  have hn (σ : Gal F) : wideIso e (n σ) = m σ := (wideIso e).apply_symm_apply _
  have hnc (σ τ : Gal F) : n (σ * τ) = n σ * action C σ (n τ) := by
    apply (wideIso e).injective
    rw [map_mul, hact, hn, hn, hn, hcross]
  obtain ⟨x, hx⟩ := D.psiAdelic_surjective t
  have hnx (σ : Gal F) : wideMap (r ≫ i) (n σ) = x * (action G σ x)⁻¹ := by
    apply (wideIso D.groupIso).injective
    change D.psiAdelic _ = D.psiAdelic _
    rw [← hsquare, hn, ht, ← hx, D.psiAdelic_action, map_mul, map_inv]
    group
  obtain ⟨v, a, g, hg, hv⟩ := correction hr n (hm.comp _) hnc x hnx
  refine ⟨wideIso e v, geomIso D.groupIso a, g, ?_, fun σ => ?_⟩
  · rw [hsquare, ← hx, ← map_mul, hg, map_mul, D.psiAdelic_diagonal,
      TwistedInnerForm.linearPart, D.phiAdelic_eq, mul_inv_cancel_right]
  · obtain ⟨c, hc⟩ := hv σ
    refine ⟨geomIso e c, ?_⟩
    rw [← wideIso_diagonal, hc, map_mul, map_inv, map_mul, hn, hact]

private theorem projected_defect {A : Type*} [Group A] {g u s t : A} (z : A)
    (hg : g * u = u * s) (ht : Commute t u) :
    z * g * u * (t * s)⁻¹ * u⁻¹ = z * t⁻¹ := by
  rw [mul_assoc z g, hg]
  calc
    _ = z * (u * t⁻¹) * u⁻¹ := by group
    _ = _ := by rw [← ht.inv_left.eq]; group

/-- After a geometric change on the cover, both the discrepancy and the
remaining torus correction are central geometric points. -/
theorem central_correction (H : R.InnerLaws D) (hU : R.IsInnerLift D U)
    (m : Gal F → WidePoints R.CG) (hm : IsLocallyConstant m)
    (hcross : ∀ σ τ, m (σ * τ) = m σ * (diagonal R.CG (U σ) * action R.CG σ (m τ) *
      (diagonal R.CG (U σ))⁻¹))
    (t : WidePoints L.group) (ht : ∀ σ, wideMap (R.πG ≫ R.dG) (m σ) =
      t * diagonal L.group (D.u σ) * (action L.group σ t)⁻¹ * (diagonal L.group (D.u σ))⁻¹) :
    ∃ (X : WidePoints R.CG) (z : Geom L.group) (g : Global.AdelicGroupPoints F G),
      IsCentralPoint z ∧ wideMap (R.πG ≫ R.dG) X * t = diagonal L.group z * D.linearPart g ∧
      ∀ σ, ∃ c : Geom R.CG, IsCentralPoint c ∧
        diagonal R.CG c = X * m σ * (diagonal R.CG (U σ) * action R.CG σ X *
          (diagonal R.CG (U σ))⁻¹)⁻¹ := by
  obtain ⟨V, a, g, hg, hv⟩ := chart_correction hU m hm hcross t ht
  obtain ⟨b, z, hz, hb⟩ := geometricCoverFactorization R a
  change a = onPoints (R.πG ≫ R.dG) b * z at hb
  let X := (diagonal R.CG b)⁻¹ * V
  have hX : wideMap (R.πG ≫ R.dG) X * t = diagonal L.group z * D.linearPart g := by
    unfold X
    rw [map_mul, map_inv, InnerAbCore.wideMap_diagonal, mul_assoc, hg, hb, map_mul]
    group
  refine ⟨X, z, g, hz, hX, fun σ => ?_⟩
  obtain ⟨k, hk⟩ := hv σ
  let c := b⁻¹ * k * (U σ * (σ • b) * (U σ)⁻¹)
  have hc : diagonal R.CG c = X * m σ * (diagonal R.CG (U σ) * action R.CG σ X *
      (diagonal R.CG (U σ))⁻¹)⁻¹ := by
    unfold X c
    simp only [map_mul, map_inv, hk, InnerAbCore.action_diagonal']
    group
  refine ⟨c, H.kernel_central _ ?_, hc⟩
  have hp : onPoints (R.πG ≫ R.dG) c = z * (σ • z)⁻¹ := by
    have : IsAffineHom L.group.X.hom := R.coverG.isConnectedReductive.isAffineHom
    have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
    have hinj : Function.Injective (diagonal L.group) :=
      CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
        (S := F) (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F))
    apply hinj
    rw [← InnerAbCore.wideMap_diagonal, hc]
    simp only [map_mul, map_inv, wideMap_action, ht]
    rw [← compare_conjugators H hU σ (action L.group σ (wideMap (R.πG ≫ R.dG) X))]
    calc
      _ = (wideMap (R.πG ≫ R.dG) X * t) * diagonal L.group (D.u σ) *
          (action L.group σ (wideMap (R.πG ≫ R.dG) X * t))⁻¹ * (diagonal L.group (D.u σ))⁻¹ := by
        rw [map_mul (action L.group σ) _ t]
        group
      _ = _ := by
        rw [hX, map_mul, InnerAbCore.action_diagonal']
        exact projected_defect _ (H.descent g σ)
          (H.diag_central_L _ (H.smul_central σ z hz) _)
  rw [hp]
  exact ((center L.group).carrier _).mul_mem hz
    (((center L.group).carrier _).inv_mem (H.smul_central σ z hz))

end Langlands.Stabilization.TwistedElliptic.InnerImage

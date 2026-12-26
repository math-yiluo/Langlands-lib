import Langlands.Stabilization.TwistedElliptic.CriterionTransporter
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.Elliptic.FirstObstructionDescent

/-! # Rational points from diagonal chart values -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

/-- `ψ` is injective on geometric adelic points. -/
theorem psiAdelic_injective : Function.Injective D.psiAdelic := by
  intro a b h
  rw [psiAdelic_apply, psiAdelic_apply] at h
  have h' := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)).injective h
  have hinv : D.groupIso.hom.hom.hom ≫ D.groupIso.inv.hom.hom = 𝟙 _ := by
    exact congrArg (fun f => f.hom.hom) D.groupIso.hom_inv_id
  apply (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm.injective
  calc (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm a
      = (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm a ≫
          D.groupIso.hom.hom.hom ≫ D.groupIso.inv.hom.hom := by
        rw [hinv, Category.comp_id]
    _ = (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm b ≫
          D.groupIso.hom.hom.hom ≫ D.groupIso.inv.hom.hom := by
        rw [← Category.assoc, h', Category.assoc]
    _ = (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm b := by
        rw [hinv, Category.comp_id]

/-- An adelic point whose chart value is diagonal is rational. This expresses
`G(𝔸_F) ∩ G(F̄) = G(F)` inside the geometric adelic points. -/
theorem exists_rational_of_phiAdelic_eq_diagonal (hG : IsConnectedReductive G)
    {δ : Lie.AffinePoints G 𝔸[F]} {g : Geom L.group}
    (h : D.phiAdelic δ = diagonal L.group g) :
    ∃ p : rationalPoints G, δ = adelicPoint p ∧ D.phi (geometricPoint p) = g := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hψ : D.psiAdelic (extend G δ) =
      D.psiAdelic (diagonal G ((geomIso D.groupIso).symm (g * D.origin⁻¹))) := by
    rw [psiAdelic_diagonal, MulEquiv.apply_symm_apply, map_mul, map_inv, ← h, phiAdelic_eq]
    group
  have hext := D.psiAdelic_injective hψ
  obtain ⟨z, hz⟩ := Elliptic.exists_affineMap_ofId_eq_of_includeRight G
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F) δ _ hext
  refine ⟨(GaloisPointComparison.rationalCoeffEquiv F G).symm z, ?_, ?_⟩
  · rw [← hz, adelicPoint, MulEquiv.apply_symm_apply]
  · have hd : diagonal G (geometricPoint ((GaloisPointComparison.rationalCoeffEquiv F G).symm z)) =
        diagonal G ((geomIso D.groupIso).symm (g * D.origin⁻¹)) := by
      rw [← extend_adelicPoint, adelicPoint, MulEquiv.apply_symm_apply, hz, hext]
    have hinj : Function.Injective (diagonal G) :=
      CocharacterDatum.affineMap_injective (G := G) _
        (Algebra.TensorProduct.includeLeft_injective (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F))
    rw [hinj hd, phi, chartMap, MulEquiv.apply_symm_apply, inv_mul_cancel_right]

end TwistedInnerForm

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

omit [NumberField F] in
/-- The cochain `x u_σ σ(x)⁻¹` has the defect of `u`, which is central. -/
theorem defect_translatedCochain (x : Geom L.group) (σ τ : Gal F) :
    defect (D.translatedCochain x) σ τ = defect D.u σ τ := by
  have hc := InnerFormTransport.commute_of_isCentralPoint (D.defect_central σ τ) x
  calc defect (D.translatedCochain x) σ τ = x * defect D.u σ τ * x⁻¹ := by
        simp only [defect, translatedCochain, smul_mul', smul_inv', mul_smul]
        group
    _ = defect D.u σ τ := by
        rw [← hc.eq]
        group

omit [NumberField F] in
/-- The cochain `x u_σ σ(x)⁻¹` is locally constant. -/
theorem translatedCochain_isLocallyConstant (x : Geom L.group) :
    IsLocallyConstant (D.translatedCochain x) := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have := L.quasiSplit.isConnectedReductive.smooth
  exact D.u_cont.comp₂ (StableIndexCount.smul_locallyConstant L.group x)
    (fun v s => x * v * s⁻¹)

/-- Langlands' criterion, final step. Suppose `x₁ ∈ G*(F̄)` and `y ∈ G(𝔸_F)`
satisfy `x₁ φ(y⁻¹ δ θ(y)) θ*(x₁)⁻¹ = q` on geometric adelic points, and the
cochain `x₁ u_σ σ(x₁)⁻¹` lies in `Z_{J_q} I_q`. If `q` is special and
`I_q ≤ J_q`, then `δ` has a global special prenorm with point `q`. -/
theorem hasGlobalPrenorm_of_geometric (hG : IsConnectedReductive G) {q : Geom L.group}
    (hq : D.IsSpecialPoint q) (hIJ : L.I q ≤ L.J q)
    {δ y : Lie.AffinePoints G 𝔸[F]} {x₁ : Geom L.group}
    (hx : diagonal L.group x₁ *
        D.phiAdelic (y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y) *
        (wideMap L.twist.hom (diagonal L.group x₁))⁻¹ = diagonal L.group q)
    (hfac : ∀ σ, ∃ b ∈ L.centerJ q, ∃ c ∈ L.I q, D.translatedCochain x₁ σ = b * c) :
    D.HasGlobalPrenorm δ q := by
  obtain ⟨A₀, hA₀q, hA₀⟩ := hq
  have hφ : D.phiAdelic (y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y) =
      diagonal L.group (x₁⁻¹ * q * L.group.affinePointsTarget L.twist.hom _ x₁) := by
    rw [wideMap_diagonal] at hx
    rw [map_mul, map_mul, map_inv, ← hx]
    group
  obtain ⟨p, hp, hphi⟩ := D.exists_rational_of_phiAdelic_eq_diagonal hG hφ
  have htr : D.translate x₁ (geometricPoint p) = q := by
    change x₁⁻¹⁻¹ * D.phi _ * geomAut L.twist x₁⁻¹ = q
    rw [hphi, inv_inv, map_inv, InnerFormTransport.geomAut_apply]
    group
  have hdesc : D.Descent q (D.translatedCochain x₁) := by
    have := ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint p) x₁).1 ⟨p, rfl⟩
    rwa [htr] at this
  choose b hb c hc hbc using hfac
  subst hA₀q
  refine ⟨p, y, hp,
    { point := A₀.point
      quasiSemisimple := A₀.quasiSemisimple
      a := D.translatedCochain x₁
      continuous := D.translatedCochain_isLocallyConstant x₁
      mem := fun σ => by
        rw [hbc σ]
        exact (L.J A₀.point).mul_mem (Subgroup.mem_inf.1 (hb σ)).1 (hIJ (hc σ))
      defect_eq := D.defect_translatedCochain x₁
      descent := hdesc }, rfl, ⟨hA₀.1, fun σ => ⟨c σ, hc σ, fun t ht => ?_⟩⟩, x₁, htr, rfl⟩
  have hm : c σ * t * (c σ)⁻¹ ∈ L.J A₀.point :=
    hIJ ((L.I A₀.point).mul_mem ((L.I A₀.point).mul_mem (hc σ) ht) ((L.I A₀.point).inv_mem (hc σ)))
  have hcomm := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 (hb σ)).2 _ hm
  change D.translatedCochain x₁ σ * t * (D.translatedCochain x₁ σ)⁻¹ = _
  rw [hbc σ]
  calc b σ * c σ * t * (b σ * c σ)⁻¹ = b σ * (c σ * t * (c σ)⁻¹) * (b σ)⁻¹ := by group
    _ = (c σ * t * (c σ)⁻¹) * b σ * (b σ)⁻¹ := by rw [hcomm]
    _ = c σ * t * (c σ)⁻¹ := by group

end TwistedInnerForm

end Langlands.Stabilization.TwistedElliptic

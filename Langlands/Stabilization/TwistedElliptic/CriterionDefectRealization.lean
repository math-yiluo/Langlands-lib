import Langlands.Stabilization.TwistedElliptic.CriterionProjectiveTwist
import Langlands.Stabilization.TwistedElliptic.CriterionStableCorrection
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain

/-! # Reduction to realization of a geometric central defect -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

set_option backward.isDefEq.respectTransparency false

/-- A geometric central factor set realized by a locally constant cochain
over the geometric adeles is already realized over the algebraic closure. -/
def CentralDefectRealizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsSimplyConnected G → ∀ z : Gal F → Gal F → Geom G, (∀ σ τ, IsCentralPoint (z σ τ)) →
    ∀ m : Gal F → WidePoints G, IsLocallyConstant m →
    (∀ σ τ, m σ * action G σ (m τ) * (m (σ * τ))⁻¹ = diagonal G (z σ τ)) →
    ∃ n : Gal F → Geom G, IsLocallyConstant n ∧ ∀ σ τ, defect n σ τ = z σ τ

namespace Adelic

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem diagonal_inj_sc (hG : IsSimplyConnected G) : Function.Injective (diagonal G) := by
  have := hG.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact CocharacterDatum.affineMap_injective (G := G) _
    (Algebra.TensorProduct.includeLeft_injective
      (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F))

private theorem diagonal_central {z : Geom G} (hz : IsCentralPoint z) :
    diagonal G z ∈ (center G).carrier (TransporterConcrete.base F) :=
  (center G).comp_mem (Langlands.AlgebraicGeometry.PointTopology.ringTestMap F
    (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F)) hz

private theorem quotient_mul {M : Type*} [Group M] (a b c x y t : M)
    (h : a * b * c⁻¹ = x * y * t⁻¹) (hz : Commute (a * b * c⁻¹) (c * t⁻¹)) :
    c * t⁻¹ = a * x⁻¹ * (x * (b * y⁻¹) * x⁻¹) := by
  calc
    _ = (c * t⁻¹) * (a * b * c⁻¹) * (a * b * c⁻¹)⁻¹ := by group
    _ = (a * b * c⁻¹) * (c * t⁻¹) * (x * y * t⁻¹)⁻¹ := by
      rw [← hz.eq, h]
    _ = _ := by group

/-- Two cochains with the same geometric central defect differ by a
crossed cocycle for the inner form attached to the geometric cochain. -/
theorem diagonal_of_matching_defect (hG : IsSimplyConnected G)
    (m : Gal F → WidePoints G) (hm : IsLocallyConstant m)
    (n : Gal F → Geom G) (hn : IsLocallyConstant n)
    (hz : ∀ σ τ, IsCentralPoint (defect n σ τ))
    (hd : ∀ σ τ, m σ * action G σ (m τ) * (m (σ * τ))⁻¹ = diagonal G (defect n σ τ)) :
    ∃ v : WidePoints G, ∀ σ, v * m σ * (action G σ v)⁻¹ ∈ (diagonal G).range := by
  obtain ⟨H, hH, ψ, hψ, hact⟩ := exists_twisted_action n hG hn hz
  let w := fun σ => m σ * (diagonal G (n σ))⁻¹
  have hw : IsLocallyConstant (ψ ∘ w) :=
    (hm.mul (hn.comp (diagonal G)).inv).comp ψ
  have hc (σ τ : Gal F) : ψ (w (σ * τ)) = ψ (w σ) * action H σ (ψ (w τ)) := by
    rw [hact, ← map_mul]
    apply congrArg ψ
    unfold w
    rw [map_mul, map_inv]
    apply quotient_mul
    · rw [hd, defect, map_mul, map_mul, map_inv, action_diagonal_smul]
    · rw [hd]
      exact GroupScheme.commute_of_mem_center (diagonal_central (hz σ τ)) _
  obtain ⟨u, hu⟩ := crossedRealization H hH (ψ ∘ w) hw hc
  obtain ⟨v, rfl⟩ := ψ.surjective u
  refine ⟨v, fun σ => ?_⟩
  have h := hu σ
  rw [Function.comp_apply, hact, ← map_inv, ← map_mul, ← map_mul, hψ] at h
  have h' := (diagonal G).range.mul_mem h
    (show diagonal G (n σ) ∈ (diagonal G).range from ⟨n σ, rfl⟩)
  convert h' using 1
  unfold w
  group

end Adelic

/-- Central defect realization is sufficient for the general adelic
change of base point. -/
theorem simplyConnectedDefect_of_realization (h : CentralDefectRealizationStatement.{u}) :
    SimplyConnectedDefectStatement.{u} := by
  intro F _ _ G hG m hm hd
  choose z hz using fun σ τ => MonoidHom.mem_range.mp (hd σ τ).1
  have hc (σ τ) : IsCentralPoint (z σ τ) := by
    apply InnerFormCochain.isCentralPoint_of_commute hG.isSemisimple.isConnectedReductive
    intro x
    apply diagonal_inj_sc hG
    rw [map_mul, map_mul, hz]
    exact (GroupScheme.commute_of_mem_center (hd σ τ).2 _).eq
  obtain ⟨n, hn, he⟩ := h G hG z hc m hm fun σ τ => (hz σ τ).symm
  exact diagonal_of_matching_defect hG m hm n hn (fun σ τ => by rw [he]; exact hc σ τ)
    (fun σ τ => by rw [he, hz])

/-- Changing the base point leaves a central defect unchanged. -/
theorem realization_of_simplyConnectedDefect (h : SimplyConnectedDefectStatement.{u}) :
    CentralDefectRealizationStatement.{u} := by
  intro F _ _ G hG z hz m hm hd
  obtain ⟨v, hv⟩ := h G hG m hm fun σ τ => by
    rw [hd]
    exact ⟨⟨z σ τ, rfl⟩, diagonal_central (hz σ τ)⟩
  choose n hn using fun σ => MonoidHom.mem_range.mp (hv σ)
  have hi := diagonal_inj_sc hG
  refine ⟨n, ?_, fun σ τ => ?_⟩
  · have := hG.isSemisimple.isConnectedReductive.isAffineHom
    have := hG.isSemisimple.isConnectedReductive.smooth
    obtain ⟨D, hD, hfix⟩ := AdelicCoefficient.exists_open_fix G v
    have ho := AdelicCoefficient.isLocallyConstant_orbit _ v hD D.one_mem hfix
    have hw : IsLocallyConstant (diagonal G ∘ n) := by
      have he : diagonal G ∘ n = fun σ => v * m σ * (action G σ v)⁻¹ := funext hn
      rw [he]
      exact (hm.comp (v * ·)).mul ho.inv
    simpa only [Function.comp_def, Function.leftInverse_invFun hi _] using
      hw.comp (Function.invFun (diagonal G))
  · apply hi
    have hστ : action G (σ * τ) v = action G σ (action G τ v) := by
      rw [map_mul]
      rfl
    rw [defect, map_mul, map_mul, map_inv, ← action_diagonal_smul, hn, hn, hn,
      map_mul, map_mul, map_inv, hστ]
    have hc := GroupScheme.commute_of_mem_center (diagonal_central (hz σ τ)) v
    calc
      _ = v * (m σ * action G σ (m τ) * (m (σ * τ))⁻¹) * v⁻¹ := by group
      _ = _ := by rw [hd, ← hc.eq]; group

theorem langlandsCriterion_of_realization (hcov : InnerImageCoversStatement.{u})
    (h : CentralDefectRealizationStatement.{u}) : LanglandsCriterionStatement.{u} :=
  langlandsCriterion_of_defect hcov (simplyConnectedDefect_of_realization h)

end Langlands.Stabilization.TwistedElliptic

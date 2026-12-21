import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoTransfer
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorelsProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoRegularityProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferProof
import Langlands.Global.AdelicRankOneGaloisOrbitHeight

/-! # Specialization of completed transfer to both exchanges of GL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open GLTwoTransfer

local notation "Gₐ" => AdelicGroupPoints ℚ GLTwo.G

private theorem exchange_map (g : Gₐ) :
    AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G (GLTwo.G.innerIso GLTwo.w).hom g =
      adjoint (MulEquiv.refl _) exchange g :=
  AdelicGroupPoints.map_innerIso_hom ℚ GLTwo.G GLTwo.w g

private theorem pinned_exchange_map (g : Gₐ) :
    AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G (GLTwo.θ ≪≫ GLTwo.G.innerIso GLTwo.w).hom g =
      adjoint pinned exchange g := by
  rw [Iso.trans_hom, AdelicGroupPoints.map_apply, affinePointsTarget_apply,
    Grp.comp_hom_hom, ← Category.assoc]
  exact AdelicGroupPoints.map_innerIso_hom ℚ GLTwo.G GLTwo.w (pinned g)

private theorem hasTransfer_of_exchange (hT : InducedTransferStatement)
    (θ : Gₐ ≃* Gₐ) (τ : GLTwo.G ≅ GLTwo.G)
    (hτ : ∀ g, AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G τ.hom g = adjoint θ exchange g)
    (b : GLTwoBorels) (e : GLTwo.Exchange b.X b.Y τ) : HasTransfer b θ := by
  let tr : b.X.Transport b.Y (adjoint θ exchange) :=
    ⟨b.compatible, τ, e.parabolic, e.levi, e.radical, hτ, e.embedding, e.onLevi, e.onRadical⟩
  let Γ := parabolicQuotientSubgroup ℚ b.X.p b.X.iU b.X.l
  obtain ⟨hB, hC, h⟩ := hT ℚ GLTwo.G b.X b.Y θ exchange tr Γ rfl 1 1
    (fun _ _ => rfl) (fun _ _ => rfl) continuous_const continuous_const (fun _ _ => rfl)
    (by intros; simp)
  refine ⟨hB, hC, ?_⟩
  intro B C
  obtain ⟨T, hr, ht, hu⟩ := h B C
  refine ⟨T, hr, ?_, ?_, ?_, hu⟩
  · intro a x v hv
    obtain ⟨z, rfl, hz⟩ := (B.model.graph x v).mpr hv
    obtain ⟨hm, he⟩ := hr a
    apply (C.model.graph _ _).mp
    refine ⟨⟨_, hm z z.property⟩, rfl, ?_⟩
    rw [he z]
    funext g
    rw [transfer_apply, hz]
    simp [point]
  · intro a x
    simpa only [characterTwist_apply, MonoidHom.one_apply, Circle.coe_one, one_smul] using ht a x
  · intro a g x
    have hc := isTwistedTransfer_of_realizes θ 1 Γ (fun _ _ => rfl) exchange a
      (norm_characterTwist B.right.norm 1) (norm_characterTwist C.right.norm 1)
      B.R C.R (T a) (hr a)
    simpa only [characterTwist_apply, MonoidHom.one_apply, Circle.coe_one, one_smul] using hc g x

/-- Specialize both exchanges to the same measured Borel presentations. -/
theorem glTwoTransfer_of_inducedTransfer (hB : GLTwoBorelsStatement)
    (hR : GLTwoRegularityStatement.{0}) (hT : InducedTransferStatement) : GLTwoTransferStatement := by
  obtain ⟨hw, _, hp⟩ := hR (CommRingCat.of ℚ)
  exact ⟨hB, ⟨hw, exchange_map, fun b =>
    hasTransfer_of_exchange hT _ _ exchange_map b b.ordinary⟩,
    ⟨hp, pinned_exchange_map, fun b =>
    hasTransfer_of_exchange hT _ _ pinned_exchange_map b b.pinned⟩⟩

/-- Completed discrete transfer for the ordinary and pinned exchanges of GL₂ over ℚ. -/
theorem glTwoTransfer : GLTwoTransferStatement :=
  glTwoTransfer_of_inducedTransfer glTwoBorels glTwoRegularity inducedTransfer

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi

import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoStandard
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoTransferProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroActionProof

/-! # The common return operator for the ordinary and pinned exchanges -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.Global Langlands.Global.AdelicGroupPoints GLTwoTransfer

local notation "Ad" => AdelicGroupPoints ℚ GLTwo.G

set_option maxHeartbeats 800000 in
private theorem standardTwist_of_transfer (b : GLTwoBorels)
    (I : b.Y.Space ≃ₗᵢ[ℂ] b.X.Space) (hI : b.Y.IsStandardAtZero b.X I)
    (B : b.X.RealizedAction 1 (parabolicQuotientSubgroup ℚ b.X.p b.X.iU b.X.l))
    (θ : Ad ≃* Ad) (ht : HasTransfer b θ) :
    b.HasStandardTwist I B.ρ B.R θ := by
  obtain ⟨C⟩ := ht.2.1
  obtain ⟨T, hT, _⟩ := ht.2.2 B C
  obtain ⟨hi, hit⟩ := standardAtZeroAction b.Y b.X b.compatible
    C.ρ B.ρ C.right B.right I hI
  refine ⟨C.ρ, C.R, T, C.right, hi, hit 1, fun a => ⟨hT a, ?_⟩⟩
  exact twistCovariant_trans (isTwistedTransfer_of_realizes θ 1 _ (fun _ _ => rfl)
    exchange a (norm_characterTwist B.right.norm 1) (norm_characterTwist C.right.norm 1)
    B.R C.R (T a) (hT a)) (hit 1)

set_option maxHeartbeats 800000 in
/-- Use the same upper model and standard lower-to-upper operator in both exchanges. -/
theorem glTwoStandard_of_transfer (ht : GLTwoTransferStatement) : GLTwoStandardStatement := by
  refine ⟨ht.1, fun b => ?_⟩
  obtain ⟨he, I, hI, hu, hs, ha, _⟩ := standardAtZero b.Y b.X b.compatible
  have ho := ht.2.1.2.2 b
  have hp := ht.2.2.2.2 b
  obtain ⟨B⟩ := ho.1
  exact ⟨he, I, hI, hu, hs, ha, B.ρ, B.R, B.right,
    standardTwist_of_transfer b I hI B _ ho, standardTwist_of_transfer b I hI B _ hp⟩

/-- Both exchanges admit covariant families with a common standard return and upper action. -/
theorem glTwoStandard : GLTwoStandardStatement :=
  glTwoStandard_of_transfer glTwoTransfer

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi

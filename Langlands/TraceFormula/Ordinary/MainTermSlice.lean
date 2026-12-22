import Langlands.TraceFormula.Ordinary.ProperTermSlice
import Langlands.TraceFormula.Ordinary.MainTerm

/-! # The ordinary main term on the zero fibre of the height -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.Global.RestrictionSplitCentre Langlands.Analysis
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.Ordinary.mainTerm

universe u

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] (e : RealCharacterDual F G ≃L[ℝ] A)
  [MeasurableSpace A] [BorelSpace A] {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
  (hr : (ordinaryDatum.normOneSlice hG e).FourierRegular f)

local notation "N" => normOneSubgroup F G
local notation "L2" => Lp ℂ 2 (canonicalMeasure F G)
local notation "B" => ordinaryDatum hG e
local notation "S₀" => ordinaryDatum.normOneSlice hG e
local notation "dn" => ordinaryDatum.fibreHaar hG e
local notation "R" => canonicalL2RightAction F G centralSplitTorusCharacter hG

/-- The zero-fibre main operator before spectral compression. -/
def sliceMain : L2 →L[ℂ] L2 :=
  (S₀).operator hf hr (B).norm_action (B).orbit ((B).action_lift (fun _ h => h)) ∘L
    (B).U.toContinuousLinearEquiv.toContinuousLinearMap

theorem sliceMain_apply (x : L2) :
    sliceMain hG e hf hr x = ∫ n : N, f n.val • R n.val x ∂dn := by
  refine (ordinaryDatum.slice_operator_apply e hf hG hr (B).norm_action (B).orbit
    ((B).action_lift (fun _ h => h)) x).trans ?_
  rw [ordinaryDatum.action]
  rfl

theorem sliceMain_eq (k : C_c(N, ℂ)) (hk : ∀ᵐ n ∂dn, f n.val = k n) :
    sliceMain hG e hf hr = (mainTerm hG).operator dn k := by
  exact ContinuousLinearMap.ext fun x => (sliceMain_apply hG e hf hr x).trans
    ((integral_congr_ae (hk.mono fun n hn => congrArg (· • R n.val x) hn)).trans
      (operator_apply hG dn k x).symm)

end Langlands.TraceFormula.Ordinary.mainTerm

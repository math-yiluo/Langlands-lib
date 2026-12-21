import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroActionProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroIndependence

/-! # The standard square at zero and the compressed traces -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global

/-- The two routes around the square both give the unique standard map from `Q` to `P'`. -/
theorem standardAtZero_cocycle
    {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {P P' Q Q' : InducingParabolic D M}
    (hQP : Q.Compatible P) (hQ'P' : Q'.Compatible P')
    (hPP' : P.Compatible P') (hQQ' : Q.Compatible Q')
    {I : Q.Space →L[ℂ] P.Space} {I' : Q'.Space →L[ℂ] P'.Space}
    {A : P.Space →L[ℂ] P'.Space} {B : Q.Space →L[ℂ] Q'.Space}
    (hI : Q.IsStandardAtZero P I) (hI' : Q'.IsStandardAtZero P' I')
    (hA : P.IsStandardAtZero P' A) (hB : Q.IsStandardAtZero Q' B) :
    I'.comp B = A.comp I :=
  InducingParabolic.IsStandardAtZero.unique (hQP.trans hPP')
    (hB.comp hQQ' hQ'P' hI') (hI.comp hQP hPP' hA)

/-- Equivariance of standard operators supplies the last input for comparing traces. -/
theorem standardAtZeroIndependence : StandardAtZeroIndependenceStatement := by
  intro F _ _ G M _ _ _ _ _ D P P' Q Q' hQP hQ'P' hPP' hQQ' I I' A B hI hI' hA hB
  have hc : ∀ y, I' (B y) = A (I y) := fun y =>
    DFunLike.congr_fun (standardAtZero_cocycle hQP hQ'P' hPP' hQQ' hI hI' hA hB) y
  refine ⟨hc, ?_⟩
  intro ρ ρ' hρ hρ' ξ ν hmeas hmeas' T T' ht S _ _ f hf htr
  have hξ := (standardAtZeroAction P P' hPP' ρ ρ' hρ hρ' A hA).2 ξ
  exact weightedTrace_independent ν (characterTwist ρ ξ) (norm_characterTwist hρ.norm ξ)
    hmeas (characterTwist ρ' ξ) (norm_characterTwist hρ'.norm ξ) hmeas'
    T I T' I' A hξ B ht hc S f hf htr

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi

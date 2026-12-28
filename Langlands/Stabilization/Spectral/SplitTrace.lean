import Langlands.Stabilization.Spectral.WeightedFrame
import Langlands.Global.AdelicNormOneTangentFlow
import Langlands.Global.PositiveRealTorusIntrinsic

/-! # Split central velocities and the real trace pairing -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Spectral

/-- Positive split central velocities are orthogonal to the norm-one tangent
space. The real trace pairing of a closed embedding is positive on every
nonzero velocity of this kind. -/
def SplitTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ G), IsSplitTorus T.toGrp → IsCentral j →
    ∀ {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
      (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    let I := 𝓘(ℝ, smoothModel F d)
    ∀ c : ℝ → InfiniteAdelicGroupPoints F G, ContMDiff 𝓘(ℝ) I ∞ c → c 0 = 1 →
      (∀ t, ofInfinite F G (c t) ∈ PositiveRealTorus.imageSubgroup F T G j) →
      let X : smoothModel F d := mfderiv 𝓘(ℝ) I c 0 (1 : ℝ)
      (∀ Y : smoothModel F d, (∀ χ, infiniteCharacterLogDifferential F G hs χ Y = 0) →
        weightedTangentPairing hs ρ X Y = 0) ∧
      (X ≠ 0 → 0 < weightedTangentPairing hs ρ X X)

end Langlands.Stabilization.Spectral

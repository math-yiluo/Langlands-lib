import Langlands.TraceFormula.TwistedDiscrete.AdaptedFrame
import Langlands.Global.InfiniteAdelicComplexTraceForm
import Langlands.Global.InfiniteAdelicRealTrace

/-! # An adapted frame for the real trace of the adelic matrix pairing -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

/-- The real trace of the matrix trace of the two adelic tangent matrices.
A complex completion contributes twice the real part of its trace. -/
def weightedTangentPairing {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom]
    {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (ρ : MatrixRepresentation G (Fin N))
    (X Y : smoothModel F d) : ℝ :=
  letI := realAlgebra F
  Algebra.trace ℝ (InfiniteAdeleRing F)
    (Matrix.trace (adelicTangentMatrix F hs ρ X * adelicTangentMatrix F hs ρ Y))

/-- The inverse of the real trace pairing is realized by the signed tensor
of an adapted frame, with negative terms along compact directions. -/
def WeightedFrameStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom]
    {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (_ : IsConnectedReductive G)
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) (_ : Langlands.CompactIwasawa.IsMaximalCompact K)
    (ρ : MatrixRepresentation G (Fin N)) (_ : IsClosedSubgroup ρ),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    ∃ (n : ℕ) (X : Fin n → smoothModel F d) (J : Finset (Fin n)),
      AdaptedFrame hs K X J ∧ ∀ Y : smoothModel F d,
        (∑ i, ((if i ∈ J then -1 else 1) * weightedTangentPairing hs ρ Y (X i)) • X i) = Y

end Langlands.Stabilization.Spectral

import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectionShift

/-! # Smoothness of the characters `λ ∈ i𝔞*_G` on `G(F_∞)`

A target statement: the unitary character `heightTwist F G p` of `G(𝔸)`, restricted to the
archimedean points `G(F_∞)` along `ofInfinite`, is smooth for the Lie group structure
`InfiniteAdelicGroupPoints.smoothChartedSpace`. It is the hypothesis `hp` of
`selectedSubspace_heightTwist` and `isSelectedIrreducible_heightTwist_iff`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped Manifold ContDiff CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

/-- **Smoothness of `λ` at the archimedean places.** For a number field `F`, an affine group
scheme `G` over `F`, locally of finite type and smooth of relative dimension `d`, and a real
linear form `p` on `𝔞_G = RealCharacterDual F G`, the function
`y ↦ exp(i p(H_G(y)))` on `G(F_∞)` is smooth. -/
def CanonicalHeightTwistSmoothStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (p : RealCharacterDual F G →ₗ[ℝ] ℝ),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞
      (fun y => (heightTwist F G p ((ofInfinite F G).toMonoidHom y) : ℂ))

end Langlands.TraceFormula.TwistedDiscrete

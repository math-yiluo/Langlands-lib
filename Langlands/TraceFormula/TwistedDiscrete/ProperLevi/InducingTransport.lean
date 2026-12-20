import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero

/-! # Rational transport of presented inducing parabolics -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X Y : InducingParabolic D M)

/-- Rational transport from `X` to `Y` over the given adelic action `τ`.
The compatibility for the return operator has source `Y` and target `X`. -/
structure Transport (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) where
  compatible : Y.Compatible X
  ambient : G ≅ G
  parabolic : X.P ≅ Y.P
  levi : M ≅ M
  radical : X.U ≅ Y.U
  adelic : ∀ g, AdelicGroupPoints.map F G G ambient.hom g = τ g
  mapP : X.p ≫ ambient.hom = parabolic.hom ≫ Y.p
  mapM : X.l ≫ parabolic.hom = levi.hom ≫ Y.l
  mapU : X.iU ≫ parabolic.hom = radical.hom ≫ Y.iU

/-- Character multiplication on the source followed by transport to the target. -/
def transportSection (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (χ : AdelicGroupPoints F G →* Circle) (v : AdelicGroupPoints F G → ℂ) :
    AdelicGroupPoints F G → ℂ := fun g => (χ (τ.symm g) : ℂ) * v (τ.symm g)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

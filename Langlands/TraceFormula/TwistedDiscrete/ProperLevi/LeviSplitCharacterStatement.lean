import Langlands.Global.AdelicSpectralTransformSpaces
import Langlands.GroupScheme.Rational.WeylTorusNorm

/-! # Comparison of unitary characters on a Levi split component -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.RestrictionSplitCentre

/-- Two ambient characters agreeing on the canonical split component agree on the
embedded split component of every presented rational Levi. -/
def LeviSplitCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G P M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (A : CommGroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)],
    IsConnectedReductive G → IsSplitTorus A.toGrp → IsSplitTorus r.data.T.toGrp →
    ∀ χ ψ : AdelicGroupPoints F G →* Circle, (∀ z ∈ canonicalSubgroup F G, χ z = ψ z) →
      ∀ b ∈ canonicalSubgroup F M,
        χ (AdelicGroupPoints.map F M G (l ≫ p) b) = ψ (AdelicGroupPoints.map F M G (l ≫ p) b)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi

import Langlands.TraceFormula.GeometricKernel.Adelic
import Langlands.TraceFormula.GeometricKernel.Jordan

/-! # Stability of coarse classes along the rational unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints ArthurTruncation TwistedParabolic

/-- The class of a rational twisted parabolic point is unchanged by
right multiplication by a rational point of the radical. -/
def ClassStabilityStatement : Prop :=
  JordanStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left],
    IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ θ : G ≅ G, FixesPair i ν θ → ∀ b : BasedAction i ν θ, b.Transports →
    ∀ I : Index b.perm,
    let J := roots b.perm I
    ∀ o : Classes θ, ∀ p ∈ parabolic i ν J, ∀ r : lattice i ν J,
      p * adelicPointsIso F θ r.val.val ∈ o.val ↔ p ∈ o.val

end Langlands.TraceFormula.GeometricKernel.Adelic

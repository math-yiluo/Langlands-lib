import Langlands.TraceFormula.GeometricKernel.Jordan
import Langlands.TraceFormula.TwistedParabolic.Based
import Langlands.TraceFormula.TwistedParabolic.Cutoff

/-! # Quasi-semisimple parts along the rational unipotent radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme TwistedParabolic

/-- Right multiplication of a rational point of a standard twisted parabolic by a
rational point of its unipotent radical changes the quasi-semisimple part only by
twisted conjugation by a rational point of the radical. -/
def RadicalSemisimpleConjugacyStatement : Prop :=
  JordanStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left],
    IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ θ : G ≅ G, FixesPair i ν θ → ∀ b : BasedAction i ν θ, b.Transports →
    ∀ I : Index b.perm,
    let J := roots b.perm I
    ∀ d ∈ standardParabolicPoints i ν J, ∀ n ∈ standardUnipotentPoints i ν J,
    ∀ s t : rationalPoints G, IsSemisimplePart θ d s → IsSemisimplePart θ (d * n) t →
      ∃ r ∈ standardUnipotentPoints i ν J, t = r⁻¹ * s * rationalPoints.mapEquiv θ r

end Langlands.TraceFormula.GeometricKernel

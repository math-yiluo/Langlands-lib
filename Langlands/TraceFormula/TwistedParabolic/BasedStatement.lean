import Langlands.TraceFormula.TwistedParabolic.Based

/-! # Transport along the automorphism preserving a minimal pair -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

/-- The adjoint automorphism of the base point determines the action on the based torus.
It transports the standard parabolic, Levi and unipotent radical at every index. -/
def BasedStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
    IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ θ : G ≅ G, FixesPair i ν θ →
      Nonempty (BasedAction i ν θ) ∧ ∀ b : BasedAction i ν θ, b.Transports

end Langlands.TraceFormula.TwistedParabolic

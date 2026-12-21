import Langlands.TraceFormula.GeometricKernel.ClassStability
import Langlands.TraceFormula.GeometricKernel.SiegelSupport

/-! # Finiteness of the classes meeting compact support along parabolic diagonals -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic

/-- Before averaging or truncating, one finite set suffices for all rational
summands of all standard twisted parabolic diagonals with the given support. -/
def ClassFinitenessStatement : Prop :=
  JordanStatement → ClassStabilityStatement → SiegelSupportStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left],
    IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ θ : G ≅ G, FixesPair i ν θ → ∀ b : BasedAction i ν θ, b.Transports →
    ∀ Ω : Set (AdelicGroupPoints F G), IsCompact Ω →
    ∃ S : Set (Classes θ), S.Finite ∧ ∀ I : Index b.perm,
      let J := roots b.perm I
      ∀ (x : AdelicGroupPoints F G), ∀ d ∈ parabolic i ν J, ∀ n ∈ unipotent i ν J,
      ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
        z * (x⁻¹ * d * adelicPointsIso F θ (n * x)) ∈ Ω →
        ∀ o : Classes θ, d ∈ o.val → o ∈ S

end Langlands.TraceFormula.GeometricKernel.Adelic

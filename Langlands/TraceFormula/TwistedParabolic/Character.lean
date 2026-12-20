import Langlands.TraceFormula.TwistedParabolic.Rational
import Langlands.Global.ArthurParabolicSpaces
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics

/-! # Fixed spaces in the character dual and the split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global.AdelicGroupPoints

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Restriction of an ambient automorphism to a subgroup scheme presented by `p`. -/
def Restricts (s : G ≅ G) (p : H ⟶ G) (e : H ≅ H) : Prop :=
  p ≫ s.hom = e.hom ≫ p

/-- Fixed space of the action on `Hom(X_F(H), ℝ)` induced by an actual automorphism. -/
def fixedDual (e : H ≅ H) : Submodule ℝ (RealCharacterDual F H) :=
  LinearMap.ker (realCharacterDualMap F H H e.hom - LinearMap.id)

variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T} {θ : G ≅ G}

namespace BasedAction

variable (b : BasedAction i ν θ)

/-- The fixed vectors in the real cocharacter space of the maximal split torus. -/
def fixedTorus : Submodule ℝ (V T) :=
  LinearMap.ker (cocharacterMapReal b.torus.hom - LinearMap.id)

/-- The fixed vectors of Arthur's `𝔞_P` in the common minimal space. -/
def fixedA (J : Set (characterLattice T)) : Submodule ℝ (V T) :=
  ArthurRelative.aSpace T J ⊓ b.fixedTorus

/-- The fixed vectors of Arthur's `𝔞_P^Q` in the common minimal space. -/
def fixedRelative [Mono i.hom.hom.left] (D : RelativeRootReflectionData i)
    (J K : Set (characterLattice T)) : Submodule ℝ (V T) :=
  ArthurRelative.relativeSpace D J K ⊓ b.fixedTorus

end BasedAction
end Langlands.TraceFormula.TwistedParabolic

import Langlands.TraceFormula.TwistedParabolic.Based
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.GroupScheme.InnerAutomorphism

/-! # Rational normalizers in a twisted space -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

variable {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Rational points written as sections over the base. -/
abbrev Sections := Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X

/-- A rational bitorsor with a rational base point whose adjoint action is algebraic. -/
structure RationalSpace (X : Type v) extends Endoscopy.TwistedSpace (Sections G) X where
  base : X
  theta : G ≅ G
  compatible : ∀ g : Sections G, toTwistedSpace.ad base g = g ≫ theta.hom.hom.hom

variable {G} {X : Type v} {T : CommGroupScheme (Spec (CommRingCat.of F))}

namespace RationalSpace

variable (B : RationalSpace G X)

/-- Algebraic adjoint action at `d = gδ₀` is first `θ`, then conjugation by `g`. -/
def adjoint (d : X) : G ≅ G :=
  B.theta ≪≫ G.innerIso ((B.toTwistedSpace.chart B.base).symm d)

/-- Rational normalizing elements. Preservation is tested on all schemes over the field. -/
def normalizer (P : SubgroupFunctor G) : Set X := {d | Preserves (B.adjoint d) P}

/-- The left translate chart restricted to rational points of a subgroup. -/
def translate (H : Subgroup (Sections G)) : Set X :=
  B.toTwistedSpace.chart B.base '' (H : Set (Sections G))

variable [IsAffineHom G.X.hom] (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

/-- The normalizer of the standard parabolic, possibly empty. -/
def parabolic (J : Set (characterLattice T)) : Set X :=
  B.normalizer (standardParabolic i ν J)

/-- The simultaneous normalizer of the parabolic and its standard Levi. -/
def levi (J : Set (characterLattice T)) : Set X :=
  B.parabolic i ν J ∩ B.normalizer (standardLevi i ν J)

/-- A dynamic parabolic containing the given minimal parabolic. -/
def StandardAt (P : SubgroupFunctor G) : Prop :=
  (∃ z : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, P = Dynamic.parabolic z) ∧
    Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i) ≤ P

/-- Stable standard parabolics as actual subgroup functors with the inclusion order. -/
abbrev Stable := {P : SubgroupFunctor G // StandardAt i ν P ∧ Preserves B.theta P}

/-- Nonempty rational normalizers of standard parabolics, ordered as subsets of the bitorsor. -/
abbrev StandardSubsets := {Y : Set X // Y.Nonempty ∧
  ∃ P : SubgroupFunctor G, StandardAt i ν P ∧ Y = B.normalizer P}

end RationalSpace
end Langlands.TraceFormula.TwistedParabolic

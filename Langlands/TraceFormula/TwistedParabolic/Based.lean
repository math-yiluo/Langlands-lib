import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Rational.StandardParabolic
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # A rational automorphism at a minimal pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Invariance of a subgroup functor on all test schemes. -/
def Preserves (θ : G ≅ G) (H : SubgroupFunctor G) : Prop := H = H.comap θ.hom

variable [IsAffineHom G.X.hom] (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (θ : G ≅ G)

/-- Stabilization of the minimal parabolic and its standard Levi. -/
def FixesPair : Prop :=
  Preserves θ (standardParabolic i ν ∅) ∧ Preserves θ (standardLevi i ν ∅)

/-- Restriction of the automorphism to the maximal split torus with its simple system. -/
structure BasedAction where
  torus : T ≅ T
  square : i ≫ θ.hom = CommGroupScheme.groupHom torus.hom ≫ i
  simple : ∀ a, characterLattice.congr torus a ∈ simpleRelativeRoots i ν ↔
    a ∈ simpleRelativeRoots i ν

namespace BasedAction

variable {i ν θ} (b : BasedAction i ν θ)

/-- The action on roots uses inverse pullback. -/
def perm : Equiv.Perm (simpleRelativeRoots i ν) :=
  (characterLattice.congr b.torus).toEquiv.subtypeEquiv fun a => (b.simple a).symm

@[simp] theorem perm_val (a : simpleRelativeRoots i ν) :
    (b.perm a).val = characterLattice.congr b.torus a.val := rfl

/-- The image of an ordinary Levi index. -/
def image (J : Set (characterLattice T)) : Set (characterLattice T) :=
  characterLattice.congr b.torus '' J

theorem image_subset {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν) :
    b.image J ⊆ simpleRelativeRoots i ν := by
  rintro _ ⟨a, ha, rfl⟩
  exact (b.simple a).mpr (hJ ha)

/-- Transport of the three standard subgroups, on arbitrary tests. -/
def Transports : Prop :=
  ∀ J : Set (characterLattice T), J ⊆ simpleRelativeRoots i ν →
    standardParabolic i ν J = (standardParabolic i ν (b.image J)).comap θ.hom ∧
    standardLevi i ν J = (standardLevi i ν (b.image J)).comap θ.hom ∧
    standardUnipotent i ν J = (standardUnipotent i ν (b.image J)).comap θ.hom

end BasedAction
end Langlands.TraceFormula.TwistedParabolic

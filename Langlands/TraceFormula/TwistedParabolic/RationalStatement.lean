import Langlands.TraceFormula.TwistedParabolic.Rational
import Langlands.TraceFormula.TwistedParabolic.Cutoff

/-! # The orbit index classifies rational parabolic subsets -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme RationalSpace

/-- Identification of the rational normalizers with the stable standard parabolics and
with the orbit index, respecting inclusion. -/
def RationalStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
    IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ (X : Type v) (B : RationalSpace G X), FixesPair i ν B.theta →
    (∀ (d : X) (g : Sections G), B.toTwistedSpace.ad d g = g ≫ (B.adjoint d).hom.hom.hom) ∧
    (∀ P : SubgroupFunctor G, StandardAt i ν P →
      ((B.normalizer P).Nonempty ↔ Preserves B.theta P) ∧
      (Preserves B.theta P → B.normalizer P = B.translate (P.carrier (Over.mk (𝟙 _))))) ∧
    ∀ b : BasedAction i ν B.theta,
      (∀ J : Set (characterLattice T), J ⊆ simpleRelativeRoots i ν →
        (Preserves B.theta (standardParabolic i ν J) ↔ b.image J = J) ∧
        (b.image J = J ↔ ∃! I : Index b.perm, roots b.perm I = J)) ∧
      ∃ (e : Index b.perm ≃o B.Stable i ν) (n : B.Stable i ν ≃o B.StandardSubsets i ν),
        (∀ I : Index b.perm, (e I).val = standardParabolic i ν (roots b.perm I)) ∧
        (∀ P : B.Stable i ν, (n P).val = B.normalizer P.val)

end Langlands.TraceFormula.TwistedParabolic

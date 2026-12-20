import Langlands.TraceFormula.TwistedParabolic.Rational
import Langlands.TraceFormula.TwistedParabolic.Cutoff
import Langlands.Global.AdelicNormalizerConjugation

/-! # Rational twisted Levi decomposition and principal adelic images -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme Global Global.AdelicGroupPoints Global.ArthurTruncation

/-- The principal adelic point of a rational section. -/
def principal (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))) :
    Sections G →* AdelicGroupPoints F G :=
  (rational F G).comp (basePointEquiv (G := G)).toMonoidHom

/-- Rational images of all three standard subgroups, and twisted Levi decomposition
for every nonempty standard parabolic subset. -/
def LeviStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    [Mono i.hom.hom.left], IsMaximalSplitTorus i →
    ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ J : Set (characterLattice T), J ⊆ simpleRelativeRoots i ν →
    haveI : IsClosedImmersion (Standard.leviHom i ν J).hom.hom.left :=
      Standard.isClosedSubgroup_leviHom i ν J
    haveI : IsAffine (Standard.leviScheme i ν J).X.left :=
      isAffine_of_isAffineHom (Standard.leviHom i ν J).hom.hom.left
    (standardParabolicPoints i ν J).map (principal F G) =
      parabolicRationalImage (Standard.parabolicHom i ν J) ∧
    (standardLeviPoints i ν J).map (principal F G) =
      parabolicRationalImage (Standard.leviHom i ν J) ∧
    (standardUnipotentPoints i ν J).map (principal F G) =
      parabolicRationalImage (Standard.unipotentHom i ν J) ∧
    ∀ (X : Type v) (B : RationalSpace G X), FixesPair i ν B.theta →
      (B.parabolic i ν J).Nonempty →
      Preserves B.theta (standardLevi i ν J) ∧
      Preserves B.theta (standardUnipotent i ν J) ∧
      (∀ d ∈ B.parabolic i ν J, Preserves (B.adjoint d) (standardUnipotent i ν J)) ∧
      B.levi i ν J = B.translate (standardLeviPoints i ν J) ∧
      Set.BijOn (fun p : X × Sections G => B.right p.1 p.2)
        (B.levi i ν J ×ˢ (standardUnipotentPoints i ν J : Set (Sections G)))
        (B.parabolic i ν J) ∧
      ∀ K : Set (characterLattice T), K ⊆ simpleRelativeRoots i ν →
        B.parabolic i ν J ⊆ B.parabolic i ν K →
        B.levi i ν J ⊆ B.levi i ν K ∧ standardUnipotent i ν K ≤ standardUnipotent i ν J

end Langlands.TraceFormula.TwistedParabolic

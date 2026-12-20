import Langlands.TraceFormula.TwistedParabolic.Character

/-! # The fixed character space is independent of the rational representative -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global.AdelicGroupPoints Global.ArthurParabolicSpaces

/-- Parabolic and Levi actions on character duals and the common fixed-space comparison. -/
def CharacterStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    [Mono i.hom.hom.left], IsMaximalSplitTorus i →
    ∀ ν : cocharacterLattice T, IsGenericCocharacter i ν →
    ∀ (X : Type v) (B : RationalSpace G X), FixesPair i ν B.theta →
    ∀ J : Set (characterLattice T), J ⊆ simpleRelativeRoots i ν →
    let P := Standard.parabolicScheme i ν J
    let M := Standard.leviScheme i ν J
    let p := Standard.parabolicHom i ν J
    let m := Standard.leviHom i ν J
    let j := realCharacterDualMap F M P (Standard.leviToParabolic i ν J)
    Function.Bijective j ∧
    (∀ d ∈ B.parabolic i ν J, ∃! e : P ≅ P, Restricts (B.adjoint d) p e) ∧
    (∀ d ∈ B.levi i ν J, ∃! e : M ≅ M, Restricts (B.adjoint d) m e) ∧
    ∀ d ∈ B.parabolic i ν J, ∀ e : P ≅ P, Restricts (B.adjoint d) p e →
      (∀ d' ∈ B.parabolic i ν J, ∀ e' : P ≅ P, Restricts (B.adjoint d') p e' →
        realCharacterDualMap F P P e.hom = realCharacterDualMap F P P e'.hom) ∧
      (∀ z ∈ B.levi i ν J, ∀ f : M ≅ M, Restricts (B.adjoint z) m f →
        j.comp (realCharacterDualMap F M M f.hom) = (realCharacterDualMap F P P e.hom).comp j ∧
        Set.BijOn j (fixedDual f) (fixedDual e)) ∧
      ∀ b : BasedAction i ν B.theta,
        (∀ v : V T, realCharacterDualMap F P P e.hom (toCharacterDual F i ν J v) =
          toCharacterDual F i ν J (cocharacterMapReal b.torus.hom v)) ∧
        Set.BijOn (toCharacterDual F i ν J) (b.fixedA J) (fixedDual e)

end Langlands.TraceFormula.TwistedParabolic

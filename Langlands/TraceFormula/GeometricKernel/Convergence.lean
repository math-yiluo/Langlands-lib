import Langlands.TraceFormula.GeometricKernel.Adelic
import Langlands.TraceFormula.GeometricKernel.Classes
import Langlands.TraceFormula.TwistedParabolic.Character
import Langlands.Global.AdelicLocalFinitenessStatement
import Langlands.Global.AdelicIwasawaStatement

/-! # Absolute convergence of the modified geometric diagonal -/

noncomputable section

universe v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic

/-- The classwise absolute geometric bound on the canonical quotient.
The finite set of classes and regularity threshold are uniform in a
compact support bound in the left chart of the rational twisted space. -/
def AbsoluteConvergenceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (X : Type v) (B : RationalSpace G X), FixesPair i ν B.theta →
    IsCompl (fixedDual B.theta) (LinearMap.range (realCharacterDualMap F G G B.theta.hom -
      LinearMap.id)) →
    ∃ (b : BasedAction i ν B.theta) (D : RelativeRootReflectionData i)
      (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅)),
    b.Transports ∧ IsMaximalCompactSubgroup F G K ∧
    let A := AdelicGroupPoints F G
    let Γ := rationalSubgroup F G
    let Z := RestrictionSplitCentre.canonicalSubgroup F G
    let H := RestrictionSplitCentre.canonicalRationalSubgroup F G
    let vol := RestrictionSplitCentre.canonicalMeasure F G
    ∀ Ω : Set A, IsCompact Ω →
      ∃ (c : ℝ) (S : Set (Classes B.theta)), S.Finite ∧
      ∀ ω : A →* Circle, Continuous ω → (∀ g ∈ Γ, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
      ∀ f : A → ℂ, IsAdelicTestFunction F G f → Function.support f ⊆ Ω →
      ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
      let k := diagonal hG hi D b hK hρ p ω f
      let kX := quotientDiagonal hG hi D b hK hρ p ω f
      let ko := fun o : Classes B.theta => kX o.val
      (∀ s : Set A, s = Set.univ ∨ (∃ o : Classes B.theta, s = o.val) →
        Measurable (kX s) ∧ (∀ x, kX s (LeftCosetSpace.mk H x) = k s x) ∧
        Integrable (kX s) vol) ∧
      (∀ o ∉ S, ko o = 0) ∧
      (∀ x, HasSum (fun o => ko o x) (kX Set.univ x)) ∧
      Summable (fun o => ∫ x, ‖ko o x‖ ∂vol) ∧
      HasSum (fun o => ∫ x, ko o x ∂vol) (∫ x, kX Set.univ x ∂vol)

end Langlands.TraceFormula.GeometricKernel.Adelic

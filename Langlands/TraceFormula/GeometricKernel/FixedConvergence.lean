import Langlands.TraceFormula.GeometricKernel.Convergence
import Langlands.Global.ArthurSiegelSetsStatement

/-! # Convergence and integrated linearity for fixed truncation data -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

/-- With the Siegel data fixed, one compact support bound gives a common
threshold and a finite set of coarse classes. On this range the integrals
are linear in the test, both with and without a class restriction. -/
def FixedConvergenceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (θ : G ≅ G), FixesPair i ν θ →
    ∀ b : BasedAction i ν θ, b.Transports →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅))
      (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
      (T₁ : V T), C.compactSubgroup = K → IsSiegelCovering hG hi hK hρ C T₁ →
    IsRelativeSiegelPartition hG hi D hK hρ →
    let A := AdelicGroupPoints F G
    let Γ := rationalSubgroup F G
    let Z := RestrictionSplitCentre.canonicalSubgroup F G
    let H := RestrictionSplitCentre.canonicalRationalSubgroup F G
    let vol := RestrictionSplitCentre.canonicalMeasure F G
    ∀ Ω : Set A, IsCompact Ω →
      ∃ (c : ℝ) (S : Finset (Classes θ)),
      ∀ ω : A →* Circle, Continuous ω → (∀ g ∈ Γ, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
      ∀ f : A → ℂ, IsAdelicTestFunction F G f → Function.support f ⊆ Ω →
      ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
      let k := diagonal hG hi D b hK hρ p ω f
      let kX := quotientDiagonal hG hi D b hK hρ p ω f
      let ko := fun o : Classes θ => kX o.val
      (∀ s : Set A, s = Set.univ ∨ (∃ o : Classes θ, s = o.val) →
        Measurable (kX s) ∧ (∀ x, kX s (LeftCosetSpace.mk H x) = k s x) ∧
        Integrable (kX s) vol ∧
        ∀ g : A → ℂ, IsAdelicTestFunction F G g → Function.support g ⊆ Ω →
          ∀ a : ℂ, (∫ x, quotientDiagonal hG hi D b hK hρ p ω (a • f + g) s x ∂vol) =
            a * (∫ x, kX s x ∂vol) + (∫ x, quotientDiagonal hG hi D b hK hρ p ω g s x ∂vol)) ∧
      (∀ o ∉ S, ko o = 0) ∧
      (∀ x, HasSum (fun o => ko o x) (kX Set.univ x)) ∧
      Summable (fun o => ∫ x, ‖ko o x‖ ∂vol) ∧
      HasSum (fun o => ∫ x, ko o x ∂vol) (∫ x, kX Set.univ x ∂vol) ∧
      (∑ o ∈ S, ∫ x, ko o x ∂vol) = ∫ x, kX Set.univ x ∂vol

end Langlands.TraceFormula.GeometricKernel.Adelic

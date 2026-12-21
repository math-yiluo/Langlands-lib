import Langlands.TraceFormula.GeometricKernel.Expansion
import Langlands.TraceFormula.GeometricKernel.RelativeDecay

/-! # A uniform bound for the modified geometric diagonal -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

/-- The threshold for boundedness comes before the truncation parameter,
the test, the character and the class restriction. The bound may depend
on all four. -/
def BoundednessStatement : Prop :=
  CutoffBoundsStatement → ExpansionStatement → OrbitPairingStatement → SiegelSupportStatement →
  KernelGrowthStatement → RadicalDecayStatement → RelativeDecayStatement →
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
    ∃ c : ℝ, ∀ p : V T, (∀ α ∈ simpleRelativeRoots i ν, c ≤ eval T α p) →
    ∀ (ω : A →* Circle) (f : A → ℂ) (s : Set A), IsAdelicTestFunction F G f →
    (∀ I : Index b.perm, let J := roots b.perm I
      (∀ d ∈ parabolic i ν J, ∀ u : lattice i ν J,
        d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) ∧
      (∀ t ∈ parabolic i ν J, ∀ y, kernel i ν hG J θ ω f s (t * y) (t * y) =
        kernel i ν hG J θ ω f s y y)) →
    let k := diagonal hG hi D b hK hρ p ω f s
    (∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ∀ y, k (z * y) = k y) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : A, ‖k x‖ ≤ B

end Langlands.TraceFormula.GeometricKernel.Adelic

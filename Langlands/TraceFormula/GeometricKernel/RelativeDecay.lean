import Langlands.TraceFormula.GeometricKernel.OrbitPairing
import Langlands.TraceFormula.GeometricKernel.RadicalDecay

/-! # Rapid decay after the signed sum over twisted upper parabolics -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

/-- On every truncated ordinary Siegel set in the norm-one group the
relative signed kernel decays faster than any inverse power of matrix height. -/
def RelativeDecayStatement : Prop :=
  OrbitPairingStatement → SiegelSupportStatement → KernelGrowthStatement → RadicalDecayStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (θ : G ≅ G), FixesPair i ν θ →
    ∀ b : BasedAction i ν θ, b.Transports →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅))
      (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅)),
    C.compactSubgroup = K → ∀ (N : ℕ) (ρ : MatrixRepresentation G (Fin N)),
    0 < N → IsClosedSubgroup ρ →
    let A := AdelicGroupPoints F G
    ∀ f : A → ℂ, IsAdelicTestFunction F G f → ∀ (T₁ p : V T) (m : ℕ),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ω : A →* Circle) (s : Set A),
    (∀ I : Index b.perm, let J := roots b.perm I
      ∀ d ∈ parabolic i ν J, ∀ u : lattice i ν J,
        d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) →
    ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ x ∈ truncatedSiegelSet hG hi D hK hρ C Q T₁ p, x ∈ normOneSubgroup F G →
      ‖relativeKernel hG hi D b hK hρ Q p ω f s x‖ *
        RepresentationGrowth.adelicHeight F G ρ x ^ m ≤ B

end Langlands.TraceFormula.GeometricKernel.Adelic

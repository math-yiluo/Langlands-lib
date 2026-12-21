import Langlands.TraceFormula.GeometricKernel.KernelGrowth
import Langlands.TraceFormula.GeometricKernel.SiegelSupport

/-! # Decay of a difference of radical averages -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

/-- Arbitrary exponential gain in the omitted simple heights, with a
fixed polynomial loss in the matrix height of the diagonal point. -/
def RadicalDecayStatement : Prop :=
  SiegelSupportStatement → KernelGrowthStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ θ : G ≅ G, FixesPair i ν θ → ∀ b : BasedAction i ν θ, b.Transports →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅))
      (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅)),
    C.compactSubgroup = K → ∀ (N : ℕ) (ρ : MatrixRepresentation G (Fin N)),
    0 < N → IsClosedSubgroup ρ →
    let A := AdelicGroupPoints F G
    ∀ f : A → ℂ, IsAdelicTestFunction F G f → ∀ r : ℝ,
    ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ I J : Index b.perm, I ⊆ J →
      let R := roots b.perm I
      let S := roots b.perm J
      ∀ (ω : A →* Circle) (s : Set A),
      (∀ d ∈ parabolic i ν R, ∀ u : lattice i ν R,
        d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) →
      ∀ x ∈ siegelSet hi hK hρ C ∅ 0, x ∈ normOneSubgroup F G →
      let H := height hi hK hρ x
      (∀ α ∈ S, -r ≤ eval T α H) →
      ∀ t : ℝ, c ≤ t → (∀ α ∈ S \ R, t ≤ eval T α H) →
        ‖kernel i ν hG S θ ω f s x x - kernel i ν hG R θ ω f s x x‖ ≤
          B * RepresentationGrowth.adelicHeight F G ρ x ^ e * Real.exp (-(m : ℝ) * t)

end Langlands.TraceFormula.GeometricKernel.Adelic

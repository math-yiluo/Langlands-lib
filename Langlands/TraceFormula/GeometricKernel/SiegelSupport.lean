import Langlands.TraceFormula.GeometricKernel.Adelic
import Langlands.Global.ArthurSiegelSets

/-! # Restriction of rational support on a relative Siegel set -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

/-- For active rational summands the simple heights differ by a bounded
amount around each orbit. Simple roots in the Levi with sufficiently
large heights can be dropped from the parabolic containing the summand. -/
def SiegelSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ θ : G ≅ G, FixesPair i ν θ → ∀ b : BasedAction i ν θ, b.Transports →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅))
      (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅)),
    C.compactSubgroup = K →
    ∀ Ω : Set (AdelicGroupPoints F G), IsCompact Ω → ∀ r : ℝ,
    ∃ c : ℝ, 0 < c ∧ ∀ I : Index b.perm,
      let J := roots b.perm I
      ∀ y ∈ siegelSet hi hK hρ C ∅ 0, y ∈ normOneSubgroup F G →
      let H := height hi hK hρ y
      (∀ α ∈ J, -r ≤ eval T α H) →
      ∀ d ∈ parabolic i ν J, ∀ n ∈ unipotent i ν J,
      ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
        z * (y⁻¹ * d * adelicPointsIso F θ (n * y)) ∈ Ω →
        (∀ a : simpleRelativeRoots i ν, |eval T a.val H - eval T (b.perm a).val H| ≤ c) ∧
        ∀ R ⊆ J, (∀ α ∈ J \ R, c < eval T α H) → d ∈ parabolic i ν R

end Langlands.TraceFormula.GeometricKernel.Adelic

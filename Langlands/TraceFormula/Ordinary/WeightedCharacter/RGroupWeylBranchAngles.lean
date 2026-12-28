import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylDescentStatement
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.LinearAlgebra.GMFamilySmoothDivision

/-! # Exposed angular frequencies of semistandard Weyl branches -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel Langlands.GMFamily
open Langlands.BruhatTits.DynamicUnipotentContainment
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open WeylOrbits WeylDescent

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean

/-- The evaluated unitary twists of the Weyl branches at a contracting
point have real linear phases. Each phase strictly dominates all others
in some direction. -/
def WeylBranchAnglesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : S.toGrp ⟶ G), IsSplitSubtorus i →
    ∀ (p : SemistandardSpectralIndex i) (m : LeviModel p) (d : CompactData p)
      (hc : torusCentralizer i ≤ p.levi) (c : cocharacterLattice S),
    Dynamic.centralizer (CommGroupScheme.groupHom c ≫ i) = p.levi →
    ∀ (t : Fˣ), Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) →
    ∀ (z : levi p), (z : rationalPoints G) = cocharPoint (CommGroupScheme.groupHom c ≫ i) t →
    let W := SemistandardWeylConjugacyQuotient i p.toLevi p.toLevi hc
    let J := Fin (rationalImageRank m.scheme)
    ∀ [Fintype W] (lift : W → CompactLift (p := p) (q := p) hc d.compact),
    (∀ w, liftClass d hc (lift w) = w) →
    ∃ b : W → (J → ℝ) →L[ℝ] ℝ,
      (∀ w x, ((m.unitaryCoordinates.symm (finiteTorusExp x)).val
        (leviPullback hc d.compact (lift w) z) : ℂ) = Complex.exp (imaginaryFactor (b w) x)) ∧
      ∀ w, ∃ x, ∀ v, w ≠ v → b v x < b w x

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

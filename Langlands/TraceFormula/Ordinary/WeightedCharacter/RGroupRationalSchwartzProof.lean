import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupRationalSchwartz
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupRationalInductionProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSmoothBasisProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralQuotientHeightProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecayProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzAction
import Langlands.Representation.Aubert.General.CanonicalRationalStructure
import Langlands.Representation.Aubert.General.InductionCentralCharacter
import Langlands.Representation.Unitary.HermitianDual
import Langlands.GroupScheme.Rational.TitsStandardParabolic

/-! # Central Schwartz data on the completed normalized standard induction -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.HarishChandraSchwartz
open Langlands.BruhatTits.SpecialCompact
open scoped InnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u w

/-- A central subgroup of `G` inside the Levi factor that acts on the inducing
representation by a character acts by the same character on the normalized induction. -/
private theorem scalar_induced {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
    (hU : IsClosed (U : Set G)) (A : SmoothRep.{0,u,w} ℂ M)
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) (hZM : Z ≤ M) (ζ : Z →* Circle)
    (hπ : ∀ (z : Z) (v : A), A.representation ⟨z.val, hZM z.property⟩ v = (ζ z : ℂ) • v)
    (z : Z) (f : (normalizedInductionFunctor h hU).obj A) :
    ((normalizedInductionFunctor h hU).obj A).representation z.val f = (ζ z : ℂ) • f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval P (inducingRepresentation h hU A) f (x * z.val) =
    (ζ z : ℂ) • Induction.eval P (inducingRepresentation h hU A) f x
  rw [Subgroup.mem_center_iff.mp (hZ z.property) x]
  let m : M := ⟨z.val, hZM z.property⟩
  let p : P := ⟨m, h.levi_le m.property⟩
  change Induction.eval P (inducingRepresentation h hU A) f ((p : G) * x) = _
  rw [normalizedInductionFunctor_covariant h hU A f p x,
    closedHalfCharacter_eq_one_of_mem_center U P hU h.le_normalizer p (hZ z.property),
    Units.val_one, one_smul, h.projection_levi]
  exact hπ z _

/-- An element acting by a scalar on the pre-Hilbert space acts by the same scalar on
the Hilbert completion. -/
private theorem scalar_completion {G : Type u} [Group G] {V : Type w} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ) {g : G} {c : ℂ}
    (h : ∀ v, ρ g v = c • v) (x : b.HilbertCompletion) :
    b.completedRepresentation g x = c • x := by
  have he : (fun y => b.completedRepresentation g y) = (fun y => c • y) :=
    b.denseRange_toHilbert.equalizer (b.completedOperator g).continuous
      (continuous_id.const_smul c) (by
        funext v
        change b.completedRepresentation g (b.toHilbert v) = c • b.toHilbert v
        rw [b.completedRepresentation_toHilbert, h, map_smul])
  exact congrFun he x

/-- For an admissible representation with `Ξ`-bounded smooth coefficients, the compact
open fixed spaces of the Hilbert completion are finite dimensional and their matrix
coefficients are bounded by multiples of `Ξ`. -/
private theorem fixed_bound {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nonempty (CompactOpenSubgroup G)] {V : Type w} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ) (ha : IsAdmissible ρ)
    {Ξ : G → ℝ} (hΞ : HasXiBoundedCoefficients Ξ ρ) (K : CompactOpenSubgroup G) :
    FiniteDimensional ℂ (fixedVectors b.completedRepresentation K.toSubgroup) ∧
    ∀ x y : fixedVectors b.completedRepresentation K.toSubgroup,
      ∃ c : ℝ, 0 ≤ c ∧ ∀ g : G, ‖⟪x.val, b.completedRepresentation g y.val⟫_ℂ‖ ≤ c * Ξ g := by
  obtain ⟨he, hf⟩ := (smoothBasis.{0,u,w} G CompactOpenSubgroup.cofinal V ρ ha b).1 K.1
  refine ⟨hf, ?_⟩
  intro x y
  obtain ⟨v, -, hv⟩ := he.ge x.property
  obtain ⟨w, -, hw⟩ := he.ge y.property
  obtain ⟨c, hc, h⟩ := hΞ w (b.toSmoothDual ha.1 v)
  refine ⟨c, hc.le, fun g => ?_⟩
  rw [← hv, ← hw, b.completedRepresentation_toHilbert, b.inner_toHilbert]
  exact h g

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- One Iwasawa compact open subgroup serves all normalized standard inductions of
irreducible representations square-integrable modulo a central subgroup: each is
nonzero, admissible and unitarizable, and every invariant positive form completion
satisfies `SchwartzData` for every closed central subgroup with a prescribed character,
with the spherical function `rationalXi` and the minimal central matrix height. -/
theorem rationalSchwartz : RationalSchwartzStatement.{u,w} := by
  intro F _ _ _ _ S G _ _ i ν hG hi hν
  obtain ⟨K, hKc, hPK, hind⟩ := rationalInduction.{u,w} hG hi hν
  refine ⟨K, hKc, hPK, ?_⟩
  intro I roots M π C _ hC _ _ mu _ hsq A
  obtain ⟨hne, ha, hu, hcoeff⟩ := hind I π C hC mu hsq
  refine ⟨hne, ha, hu, ?_⟩
  intro Z hZ hZc
  have hcent : Z ≤ centralizerPoints i := by
    have he := RationalPointFamily.canonicalPointCentralizerComparison hG i hi
    unfold RationalPointFamily.HasPointCentralizerComparison at he
    rw [he]
    exact hZ.trans (Subgroup.center_le_centralizer _)
  have hZM : Z ≤ M := hcent.trans (centralizerPoints_le_standardLeviPoints i ν roots)
  have hZP := hcent.trans (centralizerPoints_le_standardParabolicPoints i ν ∅)
  refine ⟨hZM, ?_⟩
  intro ζ hπ b N _ ρmat hmat muG _ muZ _ _ _ _ muQ hQ
  let L := rationalHeightCompactOpen ρmat hmat
  have hlevel : ∀ k ∈ L.toSubgroup, ∀ l ∈ L.toSubgroup, ∀ g,
      rationalHeight (F := F) ρmat (k * g * l) = rationalHeight (F := F) ρmat g :=
    fun _ hk _ hl => rationalHeight_mul_mul ρmat hk hl
  obtain ⟨-, hnn, hcont, hinv, hbi, hsub, hint⟩ := centralQuotientHeight Z hZ hZc
    (rationalHeight (F := F) ρmat) L (rationalHeight_nonneg ρmat) (continuous_rationalHeight ρmat)
    (isCompact_rationalHeight_le ρmat hmat) hlevel
  have : Nonempty (CompactOpenSubgroup (rationalPoints G)) := ⟨L⟩
  have hfix := fixed_bound b ha hcoeff
  refine ⟨hZ, hZc, ?_, hQ, rationalXi_pos K.isOpen hKc hPK, hnn, hcont, hinv,
    ⟨L, hbi⟩, fun d => ⟨_, isCompact_rationalHeight_le ρmat hmat d, hsub d⟩, ?_,
    fun J => (hfix J).1, fun J => (hfix J).2⟩
  · intro z
    exact scalar_completion b (scalar_induced
      (isSemidirectDecomposition_standard hG hi hν (RationalPointFamily.rootSet_subset i ν I))
      (isClosed_standardUnipotentPoints i ν roots) π.obj hZ hZM ζ hπ z)
  · obtain ⟨K₀, ho, hc, -, hbasis, hcover, -⟩ :=
      exists_constantTermPremises_of_joint jointSpecialCompactBasisExistence hG hi hν
    obtain ⟨d, hd⟩ := rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F G hG S i hi
      ν hν K₀ ho hc hbasis hcover K.toSubgroup K.isOpen hKc hPK N ρmat hmat muG
    exact ⟨d, hint muG muZ muQ hQ _ (continuous_rationalXi K.isOpen hKc hPK)
      (fun z => rationalXi_mul_of_mem_center K.isOpen hKc hPK (hZP z.property) (hZ z.property)) d hd⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

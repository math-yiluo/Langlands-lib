import Langlands.TraceFormula.Ordinary.SectionDerivatives
import Langlands.TraceFormula.Ordinary.DiagonalTrace

/-! # Section comparison with bounded operators chosen for a single test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open MeasureTheory Langlands.GMFamily
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

open SectionFamily CentralFibre OutsideSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar normed inner finite measurable borel

universe v w u

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} (H : D.HeightPairing)
  (W : L.CharacterData.{0,v}) (Q : B.Spectra.{u}) {N : S.Levi} (f : L.Tests N)

/-- Section data at a single test. In particular the chamber operators may
use a cutoff adapted to the compact types of this test. The character data
used for invariantization are common to all the tests. -/
structure TestSections where
  A : SectionFamily.{v,w} C N
  T : A.ParabolicFactorization D
  J : D.LocalSpectrum.{w,v} H
  bump : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ))
  measures : LevelMeasures (J.operators bump) C N
  realization : T.LocalRealization J
  compatible : ∀ K (k : K ≤ N) (π : P.spectrum K),
    (J.operators bump).weighted N K k π.val f = W.weighted N K k π.val f
  measurable : ∀ K (k : K ≤ N), Measurable (fun π : P.spectrum K => W.weighted N K k π.val f)
  interval : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M))
  picture : ∀ M h (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h, A.OutsidePicture M h σ η
  compact : ∀ M h, A.CompactModel M h
  casimir : ∀ M (h : M ≤ N) (σ : C.Spherical M), A.CasimirAction D h σ
  growth : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M), ∃ (d : ℕ) (c : ℝ),
    ∀ η, ‖T.chambers.localWeights M (i.trans k) i k σ η‖ ≤ c * (1 + ‖D.parameter (i.trans k) η‖)^d
  trace : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    StronglyMeasurable ((A.intertwining T.chambers.localWeights M (i.trans k)).localTrace f i k σ)
  formula : ∀ z : kernel (B.group N).A.Z,
    (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (InductionSystem.translate z ((L.atLevi N).lift f)) =
        ∑ M, S.weight N M * T.chambers.original.system.series M
          (InductionSystem.translate z ((L.atLevi N).lift f))

namespace TestSections

variable {H W Q f} (X : TestSections H W Q f) (hp : ∀ M, (C.component M).FiniteProfiles t)

/-- Differentiation and the finite alternative for support are both
consequences of the profile estimates. -/
def estimates : X.T.SectionEstimates X.J f where
  realization := X.realization
  interval := X.interval
  picture := X.picture
  bounds M K i k σ :=
    let g := X.growth M K i k σ
    let d := (X.casimir M (i.trans k) σ).bounds (X.compact M _) (hp M)
      X.T.chambers.localWeights i k f g.choose g.choose_spec.choose g.choose_spec.choose_spec
      (X.trace M K i k σ)
    ⟨d.symbol, d.lower, d.test, d.derivative, d.bound, d.uniform, d.degree, d.scale,
      d.growth, d.measurable⟩
  support M _ i k := Or.inl ((X.compact M (i.trans k)).finite_level (hp M) f)

/-- The diagonal trace uses only the realization at the given test. -/
theorem character (hn : X.A.NormalizedDiagonal) (σ : C.Spherical N) :
    σ.val.val.character (C.component N).dg ((C.level N).lift (componentTest C N f)).val =
      W.ordinary N (C.inside N σ).val f := by
  have h := (X.realization.diagonal X.bump (le_refl N) σ).and (P.regular (le_refl N) (C.inside N σ))
  have : NeZero (P.axis (le_refl N)) := by
    refine ⟨fun he => ?_⟩
    have hnz := P.normalized N
    rw [he] at hnz
    exact zero_ne_one hnz
  obtain ⟨η, ⟨I⟩, he⟩ := h.exists
  rw [P.diagonal, Multiset.singleton_inj] at he
  have hc := X.compatible N le_rfl ⟨_, P.disc_subset N (C.inside N σ).property⟩
  rw [SpectralOperators.weighted_self, SpectralOperators.weighted_self] at hc
  rw [← hc, he]
  exact I.character X.measures hn f

variable {V : S.Levi → Type} [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
  [∀ N, MeasurableSpace (V N)] [∀ N, FiniteDimensional ℝ (V N)] [∀ N, BorelSpace (V N)]
  [∀ N, MeasurableEq (L.Rep N)] {Y : D.InductionParameters V} (hy : Y.Separated)

/-- Transfer the trace identity to the fixed characters only at the
branch points on the inducing spectrum. -/
def comparison : IntertwiningComparison (Y.domain.outside D) W f where
  pairing := ⟨H.height, H.relative, H.between, H.eval⟩
  axes := X.J.axes
  model := (Y.domain.chambers X.T.chambers).extended.intertwining
    (Y.domain.chambers X.T.chambers).localWeights
  ramified M h σ hr := (X.picture M h σ).mono fun η hη => X.A.ramified M h σ η hη hr f
  split := (Y.domain.chambers X.T.chambers).original.reweight_split
    (Y.domain.chambers X.T.chambers).localWeights (Y.domain.outside D)
  bounds M K i k σ :=
    let d := (X.estimates hp).bounds M K i k σ
    ⟨d.symbol, d.lower, d.test, d.derivative, d.bound, d.uniform, d.degree, d.scale,
      d.growth, d.measurable⟩
  support := (X.estimates hp).support
  fibre M K i k σ := by
    filter_upwards [X.realization.integral X.bump X.measures f M K i k σ,
      P.regular i (C.inside M σ)] with ξ hξ hr
    have hmem : P.branch i (C.inside M σ) ξ ∈ P.spectrum K :=
      ⟨M,i,C.inside M σ,ξ, by rw [hr]; simp⟩
    exact hξ.trans (X.compatible K k ⟨_,hmem⟩)
  countable M _ := C.countable M
  regular M K i _ := hy.regular X.J.axes M K i
  measurable K k := Y.domain.measurable_mul D (Y.regularDomain K).lists
    (fun π => W.weighted N K k π f) (X.measurable K k)

/-- Pass from the translated identity at this lift to the centrally
projected comparison, including the discarded central characters. -/
def radius : RadiusComparison (Y.domain.outside D) W Q f where
  system := (Y.domain.chambers X.T.chambers).extended.system
  comparison := X.comparison hp hy
  summable M h := by
    let e : {π : (C.component M).unrestricted t // True} ≃ (C.component M).unrestricted t :=
      ⟨Subtype.val, fun π => ⟨π,trivial⟩, fun _ => rfl, fun _ => rfl⟩
    have hs := (X.compact M h).summable (hp M) ((L.atLevi N).lift f)
      X.T.chambers.globalWeights (fun _ => True)
    have hs' : Summable ((X.T.chambers.original.family M h).contribution (P.axis h)
        ((L.atLevi N).lift f)) := e.summable_iff.mp hs
    exact hs'.congr fun π => (contribution_reweight (X.T.chambers.agree H X.interval) f M h π).symm
  formula z := by
    rw [X.formula]
    exact Finset.sum_congr rfl fun M _ => congrArg (S.weight N M * ·)
      (series_reweight (X.T.chambers.agree H X.interval) f M z).symm
  compatible _ _ _ := Filter.Eventually.of_forall fun _ =>
    ⟨LinearIsometryEquiv.refl ℂ _, ContinuousLinearMap.ext fun _ => rfl,
      ContinuousLinearMap.ext fun _ => rfl⟩

end TestSections
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

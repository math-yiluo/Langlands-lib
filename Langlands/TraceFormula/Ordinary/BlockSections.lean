import Langlands.TraceFormula.Ordinary.BlockSeries
import Langlands.TraceFormula.Ordinary.TestAgreement
import Langlands.TraceFormula.Ordinary.DiagonalTrace

/-! # The fixed-radius comparison from estimates on test blocks -/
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

/-- Use the chamber realization before compression and analytic estimates
only for the entries belonging to each test block. -/
structure BlockSections where
  A : SectionFamily.{v,w} C N
  T : A.ParabolicFactorization D
  J : D.LocalSpectrum.{w,v} H
  bump : ∀ M, ContDiffBump (0 : ↥(D.a M ⊓ J.zᗮ))
  measures : LevelMeasures (J.operators bump) C N
  realization : T.LocalRealization J
  full : D.FullAxes H W.toSpectralOperators
  ambientBump : ContDiffBump (0 : full.Height N)
  measure_eq : J.measures N = W.measures N
  agree : ∀ K (k : K < N) (π : P.spectrum K), ∀ᵐ ψ ∂P.axis k.le, ∀ᵐ τ ∂W.dξ N,
    ((J.chambers N K k π.val ψ).op 1).AgreesAt
      (W.op N K k π.val (full.join k.le (ψ, τ))) f (full.cutoff N ambientBump τ)
  measurable : ∀ K (k : K ≤ N), Measurable (fun π : P.spectrum K => W.weighted N K k π.val f)
  interval : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M))
  picture : ∀ M h (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h, A.OutsidePicture M h σ η
  compact : ∀ M h, A.CompactModel M h
  casimir : ∀ M (h : M ≤ N) (σ : C.Spherical M), A.CasimirAction D h σ
  blocks : TestBlocks T.chambers.localWeights D f
  formula : ∀ z : kernel (B.group N).A.Z,
    (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (InductionSystem.translate z ((L.atLevi N).lift f)) =
        ∑ M, S.weight N M * T.chambers.original.system.series M
          (InductionSystem.translate z ((L.atLevi N).lift f))

namespace BlockSections

private def transferBounds {A : SectionFamily.{v,w} C N} {D : OutsideData C}
    {R : A.LocalWeights} {f : L.Tests N} (T : TestBlocks R D f)
    (U : P.Conull) (G : A.SphericalWeights)
    {M K : S.Levi} {i : M ≤ K} {k : K ≤ N} {σ : C.Spherical M}
    (d : (A.intertwining T.weights M (i.trans k)).DerivativeBounds D f i k σ) :
    ((U.sections (T.compressed G)).intertwining T.weights M (i.trans k)).DerivativeBounds
      (U.outside D) f i k σ :=
  ⟨d.symbol, d.lower, d.test, d.derivative, d.bound, d.uniform, d.degree, d.scale,
    d.growth, d.measurable⟩

variable {H W Q f} (X : BlockSections H W Q f) (hp : ∀ M, (C.component M).FiniteProfiles t)

theorem compatible (K : S.Levi) (k : K ≤ N) (π : P.spectrum K) :
    (X.J.operators X.bump).weighted N K k π.val f = W.weighted N K k π.val f :=
  X.J.compatible X.full f X.ambientBump X.bump X.measure_eq X.agree K k π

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

/-- The model uses the compressed split sum. Its branch trace is the
original local trace at this test. -/
def comparison : IntertwiningComparison (Y.domain.outside D) W f where
  pairing := ⟨H.height, H.relative, H.between, H.eval⟩
  axes := X.J.axes
  model := (Y.domain.sections (X.blocks.compressed X.T.chambers.globalWeights)).intertwining
    X.blocks.weights
  ramified M h σ hr := (X.picture M h σ).mono fun η hη => X.A.ramified M h σ η hη hr f
  split := (Y.domain.chambers X.T.chambers).original.reweight_split
    X.blocks.weights (Y.domain.outside D)
  bounds M K i k σ := transferBounds X.blocks Y.domain X.T.chambers.globalWeights
    (i := i) (k := k) (σ := σ)
    (X.blocks.bounds (A := X.A) i k σ (X.casimir M _ σ) (X.compact M _) (hp M))
  support M _ i k := Or.inl ((X.compact M (i.trans k)).finite_level (hp M) f)
  fibre M K i k σ := by
    filter_upwards [X.realization.integral X.bump X.measures f M K i k σ,
      P.regular i (C.inside M σ)] with ξ hξ hr
    have hmem : P.branch i (C.inside M σ) ξ ∈ P.spectrum K :=
      ⟨M,i,C.inside M σ,ξ, by rw [hr]; simp⟩
    have he := congrArg (fun g : L.RelativeTwists (i.trans k) → ℂ =>
      ∫ ψ, g (D.join i k (ξ, ψ)) ∂P.axis k) (X.blocks.localTrace (A := X.A) i k σ)
    exact he.trans (hξ.trans (X.compatible K k ⟨_,hmem⟩))
  countable M _ := C.countable M
  regular M K i _ := hy.regular X.J.axes M K i
  measurable K k := Y.domain.measurable_mul D (Y.regularDomain K).lists
    (fun π => W.weighted N K k π f) (X.measurable K k)

/-- Pass from the translated identity at this lift to the centrally
projected comparison, including the discarded central characters. -/
def radius : RadiusComparison (Y.domain.outside D) W Q f where
  system := (Y.domain.sections (X.blocks.compressed X.T.chambers.globalWeights)).system
  comparison := X.comparison hp hy
  summable M h := by
    let e : {π : (C.component M).unrestricted t // True} ≃ (C.component M).unrestricted t :=
      ⟨Subtype.val, fun π => ⟨π,trivial⟩, fun _ => rfl, fun _ => rfl⟩
    have hs := (X.compact M h).summable (hp M) ((L.atLevi N).lift f)
      X.T.chambers.globalWeights (fun _ => True)
    have hs' : Summable ((X.T.chambers.original.family M h).contribution (P.axis h)
        ((L.atLevi N).lift f)) := e.summable_iff.mp hs
    exact hs'.congr fun π => (X.blocks.contribution (X.T.chambers.agree H X.interval) M h π).symm
  formula z := by
    rw [X.formula]
    exact Finset.sum_congr rfl fun M _ => congrArg (S.weight N M * ·)
      (X.blocks.series (X.T.chambers.agree H X.interval) M z).symm
  compatible _ _ _ := Filter.Eventually.of_forall fun _ =>
    ⟨LinearIsometryEquiv.refl ℂ _, ContinuousLinearMap.ext fun _ => rfl,
      ContinuousLinearMap.ext fun _ => rfl⟩

variable (Z : ∀ N (g : L.Tests N), BlockSections H W Q g)

include Z hp hy in
/-- The invariant character expansion and absolute convergence at fixed radius. -/
theorem expansion (g : L.Tests S.ambient) :
    (invariantAt W.transforms Q t g = ∑ M, S.weight S.ambient M *
      ∫ π, Y.coefficient M π * invariantCharacter W M π g ∂P.spectralMeasure M) ∧
    ∀ M, Integrable (fun π => ‖Y.coefficient M π‖ * ‖invariantCharacter W M π g‖)
      (P.spectralMeasure M) :=
  RadiusComparison.expansion (fun N f => (Z N f).radius hp hy) g

include hp hy in
/-- Under diagonal normalization the ambient point mass is the discrete
contribution, leaving the induction from proper Levi subgroups. -/
theorem split (g : L.Tests S.ambient) (hn : (Z S.ambient g).A.NormalizedDiagonal) :
    invariantAt W.transforms Q t g =
      (C.component S.ambient).discreteAt t (C.level S.ambient) (componentTest C S.ambient g) +
      (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        IntertwiningComparison.pairIntegral (Y.domain.outside D) W g M S.ambient) +
      ∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M *
        ∫ π, Y.coefficient M π * invariantCharacter W M π g ∂P.spectralMeasure M :=
  IntertwiningComparison.invariant_split
    (fun N f => ((Z N f).radius hp hy).comparison) Q
    (fun N f => ((Z N f).radius hp hy).project) g
    ((C.component S.ambient).estimated_of_finiteProfiles t (hp _) _)
    ((Z S.ambient g).character hn)

end BlockSections
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

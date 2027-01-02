import Langlands.TraceFormula.Ordinary.CanonicalIntegral
import Langlands.TraceFormula.Ordinary.BlockSections

/-! # Projecting and splitting the original trace using forward blocks -/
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

/-- One ambient test. The formula uses the original global weights on all
central translates of its lift. -/
structure CanonicalSections where
  A : SectionFamily.{v,w} C N
  T : A.ParabolicFactorization D
  Z : LocalNormalization D N
  model : Z.ForwardModel T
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
  formula : ∀ z : kernel (B.group N).A.Z,
    (B.group N).A.D.radiusJ (B.group N).smooth (Q N).C (Q N).ν (Q N).terms.J t
      (InductionSystem.translate z ((L.atLevi N).lift f)) =
        ∑ M, S.weight N M * T.chambers.original.system.series M
          (InductionSystem.translate z ((L.atLevi N).lift f))

namespace CanonicalSections

variable {H W Q f} (X : CanonicalSections H W Q f) (hp : ∀ M, (C.component M).FiniteProfiles t)
  {M K : S.Levi}

/-- Restrict only the normalized local operators to the common regular set. -/
def blocks : BlockSections H W Q f where
  A := X.A
  T := (X.Z.domain X.T).restrict
  J := X.J
  bump := X.bump
  measures := X.measures
  realization := (X.Z.domain X.T).localRealization X.realization
  full := X.full
  ambientBump := X.ambientBump
  measure_eq := X.measure_eq
  agree := X.agree
  measurable := X.measurable
  interval := X.model.interval
  picture := X.model.picture
  compact := X.model.compact
  casimir := X.model.casimir
  blocks := LocalNormalization.CanonicalRay.testBlocks X.model.rays X.model.interval
    X.model.compact hp f
  formula := X.formula

/-- The fibre formula for the original normalized operator on the full axis. -/
theorem fibre (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) :
    ∀ᵐ ξ ∂P.axis i, (∫ ψ, (X.A.intertwining X.T.chambers.localWeights M (i.trans k)).localTrace
      f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) = W.weighted N K k (P.branch i (C.inside M σ) ξ) f := by
  filter_upwards [X.realization.integral X.bump X.measures f M K i k σ,
    P.regular i (C.inside M σ)] with ξ hξ hr
  have hmem : P.branch i (C.inside M σ) ξ ∈ P.spectrum K :=
    ⟨M,i,C.inside M σ,ξ, by rw [hr]; simp⟩
  exact hξ.trans (X.J.compatible X.full f X.ambientBump X.bump X.measure_eq X.agree K k ⟨_,hmem⟩)

include hp in
/-- Central selection before extending or compressing the operators. -/
theorem projected : (B.group N).JAt (Q N) (L.atLevi N) t f =
    ∑ M, S.weight N M * X.T.chambers.original.system.selected M f := by
  refine X.T.chambers.original.system.project f Q ?_ X.formula
  intro M h
  let e : {π : (C.component M).unrestricted t // True} ≃ (C.component M).unrestricted t :=
    ⟨Subtype.val, fun π => ⟨π,trivial⟩, fun _ => rfl, fun _ => rfl⟩
  exact e.summable_iff.mp ((X.model.compact M h).summable (hp M) ((L.atLevi N).lift f)
    X.T.chambers.globalWeights (fun _ => True))

include X hp in
/-- The outer sum still runs over the inducing Levi. -/
theorem splitSum : (B.group N).JAt (Q N) (L.atLevi N) t f = D.splitSum W N f := by
  rw [X.projected hp, OutsideData.splitSum]
  refine Finset.sum_congr rfl fun M _ => congrArg (S.weight N M * ·) ?_
  unfold InductionSystem.selected
  split
  · rename_i h
    exact X.model.integral_sum hp H f M h W X.J.axes fun K i k => X.fibre i k
  · rename_i h
    symm
    refine Eq.trans (tsum_congr (g := fun _ => (0 : ℂ)) ?_) tsum_zero
    intro σ
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases i : M ≤ K
    · have nk : ¬ K ≤ N := fun k => h (i.trans k)
      simp [splitTerm, nk]
    · simp [splitTerm, i]

/-- Absolute mass of one piece of the original expansion before integration
along the complementary relative axis. -/
def mass (i : M ≤ K) (k : K ≤ N) : ℝ :=
  ∑' σ, ∫ η, ‖D.fullTerm i k σ ((X.A.intertwining X.T.chambers.localWeights M
    (i.trans k)).localTrace f i k σ) η‖ ∂P.axis (i.trans k)

variable {V : S.Levi → Type} [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
  [∀ N, MeasurableSpace (V N)] [∀ N, FiniteDimensional ℝ (V N)] [∀ N, BorelSpace (V N)]
  [∀ N, MeasurableEq (L.Rep N)] {Y : D.InductionParameters V} (hy : Y.Separated)

include hp hy in
/-- Collecting equal constituents and integrating out one axis cannot
increase the total mass. -/
theorem induced_bound (i : M ≤ K) (k : K ≤ N) :
    (∫ π, ‖Y.coefficient K π * W.weighted N K k π f‖ ∂P.induced i) ≤ X.mass i k := by
  have B := ((X.blocks hp).comparison hp hy).branch M K i k
  refine B.integral_norm_le.trans (B.absolute.tsum_le_tsum ?_ (X.model.summable_full hp f i k))
  intro σ
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (OutsideData.integral_norm_fibre_le H i k σ _ X.J.axes (X.model.integrable hp H f i k σ))
  filter_upwards [X.fibre i k σ] with ξ hξ
  change ‖D.term i σ ξ * W.weighted N K k (P.branch i (C.inside M σ) ξ) f‖ =
    ‖D.term i σ ξ * (∫ ψ, (X.A.intertwining X.T.chambers.localWeights M
      (i.trans k)).localTrace f i k σ (D.join i k (ξ, ψ)) ∂P.axis k)‖
  rw [hξ]

end CanonicalSections
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

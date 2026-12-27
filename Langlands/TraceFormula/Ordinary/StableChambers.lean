import Langlands.TraceFormula.Ordinary.CanonicalProper

/-! # Stability of outside fixed sections under chamber normalization -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

open Langlands.GMFamily Filter MeasureTheory Langlands.Global
open scoped Classical Topology RealInnerProductSpace CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideRatios OutsideEstimate ChamberSplitting

/-- One neighbourhood works for all choices of signs in a normalized root product. -/
theorem OutsideSplitting.Normalized.eventually_nonzero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {R U : Finset E} {a : Submodule ℝ E}
    {f g : E → ℝ → ℂ} (h : Normalized R a U f g) :
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q, rootProduct a U f g Q Λ ≠ 0 := by
  have hv : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ α ∈ U,
      f α (Λ (restrictedRoot a α)) ≠ 0 ∧ g α (Λ (restrictedRoot a α)) ≠ 0 := by
    refine (eventually_all_finset U).mpr ?_
    intro α hα
    obtain ⟨-, -, hf, hf0, hg, hg0⟩ := h α hα
    have he : Tendsto (fun Λ : StrongDual ℝ a => Λ (restrictedRoot a α)) (𝓝 0) (𝓝 0) := by
      exact (continuous_id.clm_apply continuous_const).tendsto _
    exact he.eventually ((hf.continuousAt.eventually_ne (hf0 ▸ one_ne_zero)).and
      (hg.continuousAt.eventually_ne (hg0 ▸ one_ne_zero)))
  filter_upwards [hv] with Λ hΛ Q
  refine Finset.prod_ne_zero_iff.mpr fun α hα => ?_
  split_ifs
  · exact (hΛ α hα).1
  · exact (hΛ α hα).2

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {M K N : S.Levi} (D : OutsideData C)
  (h : M ≤ N) (σ : C.Spherical M)

theorem ae_nonzero_chambers :
    ∀ᵐ ω ∂P.axis h, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ Q,
      outsideChambers D h σ ω Q Λ ≠ 0 := by
  have := D.haar h
  have hr := ae_regularSet D.R (D.a M) (D.a N) (D.products M σ).choose
    ((P.axis h).map (D.parameter h))
  filter_upwards [ae_of_ae_map (D.parameter h).measurable.aemeasurable hr] with ω hω
  have hp : D.positive M ∩ subsystem D.R (D.a N) ∈
      parabolics (subsystem D.R (D.a N)) (D.a M) := by
    obtain ⟨y, hy⟩ := exists_regular_point D.R (D.a N)
    rw [subsystem_eq D.roots hy]
    exact inter_leviRoots_mem_parabolics (D.parabolic M)
  have hx := regular_coordinate (D.parabolic M) (D.antitone_a h) hω
  exact ((regular_partial (D.products M σ).choose).normalized hp hx).eventually_nonzero

namespace ChamberFactorization

variable {D} {A : SectionFamily.{v,w} C N} (T : A.ChamberFactorization D)

/-- On outside fixed vectors, stability under the two families is equivalent
as a germ. No uniformity in the vector is required. -/
theorem ae_fixed_iff :
    ∀ᵐ ω ∂P.axis h, ∀ y ∈ A.fixedSpace M h σ.val ω, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)),
      ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
        T.globalOp M h σ ω Q Λ y ∈ A.fixedSpace M h σ.val ω ↔
        T.normalized M h σ ω Q Λ y ∈ A.fixedSpace M h σ.val ω := by
  filter_upwards [T.regular M h σ, ae_nonzero_chambers D h σ] with ω hr hn y hy
  filter_upwards [hr.2.2 y hy, hn] with Λ he hc Q hQ
  rw [he Q hQ]
  constructor
  · intro hm
    simpa only [inv_smul_smul₀ (hc Q)] using
      (A.fixedSpace M h σ.val ω).smul_mem (outsideChambers D h σ ω Q Λ)⁻¹ hm
  · exact (A.fixedSpace M h σ.val ω).smul_mem _

variable {W : L.SpectralOperators.{0,v}} {H : D.HeightPairing} (X : D.FullAxes H W)
  (b : ContDiffBump (0 : X.Height N)) {s : X.HeightSection N} (i : M ≤ K) (k : K ≤ N)
  (hd : IsClosed (CentralFibre.domain (B.group N).A.Z : Set (AdelicGroupPoints F (B.group N).G)))
  (hm : LevelMeasures W C N) (hs : s.Splits)
  (hf : ∀ᵐ ω ∂P.axis (i.trans k), ∀ y ∈ A.fixedSpace M (i.trans k) σ.val ω,
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
      T.globalOp M (i.trans k) σ ω Q Λ y ∈ A.fixedSpace M (i.trans k) σ.val ω)

/-- The induced local weight and cutoff action on the canonical outside fixed space. -/
def properOp (ω : L.RelativeTwists (i.trans k)) (τ : L.Twists N) :
    WeightedOperators.{v} (L.Tests N) :=
  A.fixedOp M (i.trans k) σ.val ω (T.localWeights M (i.trans k) i k σ ω) (X.cutoff N b τ)

include hd hm hs hf in
theorem ae_canonicalProper :
    ∀ᵐ ω ∂P.axis (i.trans k), ∀ τ, Nonempty (T.ProperModel X b s i k σ ω τ
      (T.properOp σ X b i k ω τ)) := by
  filter_upwards [T.regular M (i.trans k) σ, T.ae_fixed_iff (i.trans k) σ, hf] with ω hr he hg τ
  refine ⟨T.canonicalProper X b i k σ ω τ hd hm hs hr.2.1 ?_⟩
  intro y hy
  filter_upwards [he y hy, hg y hy] with Λ hΛ hQ Q hq
  exact (hΛ Q hq).mp (hQ Q hq)

end ChamberFactorization
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary

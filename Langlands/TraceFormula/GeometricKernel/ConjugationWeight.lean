import Langlands.TraceFormula.GeometricKernel.SplitProjection

/-! # The compact-coordinate conjugation weight -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "X" => fun J => (StandardParabolicFamily.relativeSimpleRoots fam₀ (j₀ J) → ℝ)
local notation "v₀" => splitHeight D b
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "Y" => Relative b.perm
local notation "s₀" => splitSection D b
local notation "p₀" => splitProjection D b
local notation "g₀" => splitGamma D b

local instance : Fintype (Orbit b.perm) := orbitFintype D.reductive D.maximal b

/-- The cutoff in the orbit-weight coordinates, centered at zero. -/
def orbitGamma (J : Index b.perm) (z : A) (y : Y J) (k : D.K) : ℂ :=
  (g₀ J 0 z (s₀ J y) k : ℂ)

local notation "γ₀" => orbitGamma D b

/-- Product Lebesgue measure in the means of the orbit weights. -/
def orbitVolume (J : Index b.perm) : Measure (Y J) := volume

local notation "dy" => orbitVolume D b

instance orbitVolume_isAddHaarMeasure (J : Index b.perm) : (dy J).IsAddHaarMeasure := by
  unfold orbitVolume
  infer_instance

instance orbitVolume_sigmaFinite (J : Index b.perm) : SigmaFinite (dy J) := by
  unfold orbitVolume
  infer_instance

/-- Integrate the relative Gamma factor in the fixed directions. -/
def conjugationWeight (J : Index b.perm) (z : A) (k : D.K) : ℂ :=
  ∫ y, γ₀ J z y k ∂(dy J)

local notation "w₀" => conjugationWeight D b

private theorem measurable_comp_linear {Idx Idx₂ K : Type} [Fintype Idx] [Fintype Idx₂]
    [MeasurableSpace K] (L : (Idx → ℝ) →ₗ[ℝ] (Idx₂ → ℝ)) {f : (Idx₂ → ℝ) × K → ℂ}
    (hf : Measurable f) :
    Measurable (fun p : (Idx → ℝ) × K => f (L p.1, p.2)) :=
  hf.comp ((L.continuous_of_finiteDimensional.measurable.comp measurable_fst).prodMk measurable_snd)

theorem measurable_orbitGamma (J : Index b.perm) (z : A) :
    Measurable (fun p : Y J × D.K => γ₀ J z p.1 p.2) := by
  exact measurable_comp_linear (s₀ J) (D.measurable_splitGamma b J 0 z)

/-- A single compact box works for all compact coordinates and all
translations in a given compact set. -/
theorem orbitGamma_support (J : Index b.perm) {U : Set A} (hU : IsCompact U) :
    ∃ C : Set (Y J), IsCompact C ∧ ∀ z ∈ U, ∀ k : D.K,
      Function.support (fun y => γ₀ J z y k) ⊆ C := by
  choose M hM using D.splitGamma_projected_bound b J hU
  refine ⟨Set.Icc (-M) M, isCompact_Icc, ?_⟩
  intro z hz k y hy
  have hn : g₀ J 0 z (s₀ J y) k ≠ 0 := by
    intro he
    exact hy (by simp only [orbitGamma, he, Int.cast_zero])
  have hb (o : ↥(Jᶜ : Set (Orbit b.perm))) : |y o| ≤ M o := by
    have h := hM o 0 z hz (s₀ J y) k hn
    rw [sub_zero] at h
    change |p₀ J (s₀ J y) o| ≤ M o at h
    rwa [D.splitProjection_section] at h
  exact ⟨fun o => (abs_le.mp (hb o)).1, fun o => (abs_le.mp (hb o)).2⟩

/-- A compactly supported integrable majorant independent of the compact coordinate. -/
theorem orbitGamma_majorant (J : Index b.perm) {U : Set A} (hU : IsCompact U) :
    ∃ g : Y J → ℝ, Integrable g (dy J) ∧ ∀ z ∈ U, ∀ (y : Y J) (k : D.K), ‖γ₀ J z y k‖ ≤ g y := by
  obtain ⟨C,hC,hs⟩ := D.orbitGamma_support b J hU
  refine ⟨C.indicator (fun _ => (1 : ℝ)), ?_, ?_⟩
  · unfold orbitVolume
    exact (integrable_indicator_iff hC.isClosed.measurableSet).mpr
      (integrableOn_const hC.measure_lt_top.ne)
  intro z hz y k
  by_cases hy : y ∈ C
  · rw [Set.indicator_of_mem hy]
    exact D.norm_splitGamma_le_one b J 0 z (s₀ J y) k
  · have he : γ₀ J z y k = 0 := by
      by_contra hn
      exact hy (hs z hz k hn)
    rw [Set.indicator_of_notMem hy, he, norm_zero]

theorem integrable_orbitGamma (J : Index b.perm) (z : A) (k : D.K) :
    Integrable (fun y => γ₀ J z y k) (dy J) := by
  obtain ⟨g,hg,h⟩ := D.orbitGamma_majorant b J (isCompact_singleton (x := z))
  exact hg.mono' ((D.measurable_orbitGamma b J z).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun y => h z rfl y k)

theorem measurable_conjugationWeight (J : Index b.perm) (z : A) : Measurable (w₀ J z) := by
  unfold conjugationWeight orbitVolume
  exact (D.measurable_orbitGamma b J z).stronglyMeasurable.integral_prod_left'.measurable

theorem bounded_conjugationWeight (J : Index b.perm) {U : Set A} (hU : IsCompact U) :
    ∃ C : ℝ, ∀ z ∈ U, ∀ k : D.K, ‖w₀ J z k‖ ≤ C := by
  obtain ⟨g,hg,h⟩ := D.orbitGamma_majorant b J hU
  exact ⟨∫ y, g y ∂(dy J), fun z hz k => norm_integral_le_of_norm_le hg
    (ae_of_all _ fun y => h z hz y k)⟩

theorem integrable_conjugationWeight (J : Index b.perm) (z : A) (dk : Measure D.K)
    [IsFiniteMeasure dk] : Integrable (w₀ J z) dk := by
  obtain ⟨C,hC⟩ := D.bounded_conjugationWeight b J (isCompact_singleton (x := z))
  exact (integrable_const C).mono' (D.measurable_conjugationWeight b J z).aestronglyMeasurable
    (ae_of_all _ (hC z rfl))

/-- The orbit integral is independent of both the truncation parameter
and the complementary split coordinate. -/
theorem integral_splitGamma (J : Index b.perm) (t : V D.torus) (z : A)
    (v : LinearMap.ker (p₀ J)) (k : D.K) :
    let f := fun y : Y J => (g₀ J t z (D.splitEquiv b J (y,v)) k : ℂ)
    Integrable f (dy J) ∧ (∫ y, f y ∂(dy J)) = w₀ J z k := by
  intro f
  have he : f = fun y => γ₀ J z (y + -(L₀ J t)) k := by
    funext y
    simp only [f, D.splitGamma_equiv, orbitGamma, sub_eq_add_neg]
  rw [he]
  have hi := D.integrable_orbitGamma b J z k
  unfold orbitVolume at hi
  unfold conjugationWeight orbitVolume
  exact ⟨(measurePreserving_add_right volume (-(L₀ J t))).integrable_comp_of_integrable hi,
    integral_add_right_eq_self (fun y => γ₀ J z y k) _⟩

private theorem volume_empty (Idx : Type) [Fintype Idx] (h : IsEmpty Idx) :
    (volume : Measure (Idx → ℝ)) = Measure.dirac 0 :=
  Measure.volume_pi_eq_dirac (0 : Idx → ℝ)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem orbitVolume_empty (J : Index b.perm) (h : J = Set.univ) :
    dy J = Measure.dirac (0 : Y J) := by
  apply volume_empty
  rw [h]
  exact ⟨fun a => a.property (Set.mem_univ _)⟩

theorem conjugationWeight_top (z : A) (k : D.K) : w₀ Set.univ z k = 1 := by
  rw [conjugationWeight, D.orbitVolume_empty b Set.univ rfl, integral_dirac]
  simp only [orbitGamma, splitGamma, gamma_diag, Int.cast_one]

theorem conjugationWeight_of_mem_compact (J : Index b.perm) (hJ : J ≠ Set.univ)
    {z : A} (hz : z ∈ D.K) (k : D.K) : w₀ J z k = 0 := by
  have hk : D.iwasawa.height (k.val * z) = 0 := by
    rw [D.iwasawa.height_eq (q := 1) (D.K.mul_mem k.property hz) (by rw [map_one, one_mul]),
      characterLog_one]
  have hx : height D.maximal D.iwasawa D.restriction (k.val * z) = 0 := by
    simp only [height, hk, toA0, map_zero, LinearMap.zero_comp]
  simp only [conjugationWeight, orbitGamma, splitGamma, hx, neg_zero, gamma_zero,
    Matrix.one_apply_ne hJ, Int.cast_zero, integral_zero]

end Langlands.TraceFormula.Ordinary.Truncation.Data

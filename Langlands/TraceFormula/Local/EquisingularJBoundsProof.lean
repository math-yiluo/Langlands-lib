import Langlands.TraceFormula.Local.EquisingularJBoundsStatement
import Langlands.TraceFormula.Local.EquisingularSupportProof
import Langlands.TraceFormula.Local.ArthurVanishingProof
import Langlands.TraceFormula.Local.SemisimpleJ
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Bounding the equisingular integral by an orbital integral -/

noncomputable section
set_option autoImplicit false

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal Pointwise

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis LocalField
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

namespace EquisingularJBounds

section Orbit

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

/-- Thicken the compact support on the right by a compact open subgroup. -/
private theorem cutoff (K : Subgroup A) (ho : IsOpen (K : Set A)) (hc : IsCompact (K : Set A))
    (S : Set A) (hS : IsCompact S) : ∃ f : SchwartzBruhat A, ∀ x ∈ S, f x = 1 := by
  let T := S * (K : Set A)
  have hT : IsCompact T := hS.mul hc
  have hTo : IsOpen T := ho.mul_left
  let f := T.indicator (fun _ => (1 : ℂ))
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    by_cases hx : x ∈ T
    · filter_upwards [hTo.mem_nhds hx] with y hy
      unfold f
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (Set.indicator_of_notMem hy _).trans (Set.indicator_of_notMem hx _).symm
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hT
    exact Set.support_indicator_subset
  refine ⟨⟨f, hf, hs⟩, fun x hx => ?_⟩
  have hx' : x ∈ T := ⟨x, hx, 1, K.one_mem, mul_one _⟩
  exact Set.indicator_of_mem hx' (fun _ => (1 : ℂ))

variable (B : TwistedSpace A A) (p : A) {H : Subgroup A} (h : H ≤ B.centralizer p)
  (ω : A →* ℂˣ) (f : SchwartzBruhat A)

omit [T2Space A] in
private theorem continuous_orbit (ht : B.IsTopological) (hω : Continuous (fun x => (ω x : ℂ))) :
    Continuous (weightedOrbit B p h ω f) := by
  have hc : Continuous (fun x => B.conj x p) := ht.continuous_right.comp
    ((ht.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  unfold weightedOrbit
  split
  · exact hω.mul (f.continuous.comp hc)
  · exact continuous_const

variable (ν : Measure (LeftQuotient H))

private theorem integrable_of_finite (ht : B.IsTopological) (hω : Continuous (fun x => (ω x : ℂ)))
    (hfin : ∀ S : Set A, IsCompact S → ν (cosetOrbit B p h ⁻¹' S) ≠ ⊤ ∧
      ∃ b : ℝ, ∀ x, B.conj x p ∈ S → ‖(ω x : ℂ)‖ ≤ b) :
    Integrable (weightedOrbit B p h ω f) ν := by
  let S := tsupport (f : A → ℂ)
  have hS : IsCompact S := f.hasCompactSupport
  obtain ⟨hm, b, hb⟩ := hfin S hS
  obtain ⟨a, ha⟩ := hS.exists_bound_of_continuousOn f.continuous.continuousOn
  have hπ : Continuous (cosetOrbit B p h) := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (ht.continuous_right.comp
      ((ht.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id))
  have hi : Integrable ((cosetOrbit B p h ⁻¹' S).indicator (fun _ => |b * a|)) ν :=
    (integrable_indicator_iff (hS.isClosed.preimage hπ).measurableSet).mpr (integrableOn_const hm)
  refine hi.mono' (continuous_orbit B p h ω f ht hω).aestronglyMeasurable (Eventually.of_forall ?_)
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    by_cases hx : B.conj x p ∈ S
    · rw [Set.indicator_of_mem (show Quotient.mk _ x ∈ cosetOrbit B p h ⁻¹' S from hx)]
      unfold weightedOrbit
      split
      · rw [descend_mk, norm_mul]
        exact (mul_le_mul (hb x hx) (ha _ hx) (norm_nonneg _) ((norm_nonneg _).trans (hb x hx))).trans
          (le_abs_self _)
      · simpa only [Pi.zero_apply, norm_zero] using abs_nonneg (b * a)
    · rw [Set.indicator_of_notMem (show Quotient.mk _ x ∉ cosetOrbit B p h ⁻¹' S from hx)]
      have hf : f (B.conj x p) = 0 := image_eq_zero_of_notMem_tsupport hx
      unfold weightedOrbit
      split
      · rw [descend_mk, hf, mul_zero, norm_zero]
      · simp

omit [T2Space A] [IsTopologicalGroup A] in
private theorem compare (W : LeftQuotient H → ℝ) {S : Set A} (φ : SchwartzBruhat A)
    (hφ : ∀ x ∈ S, φ x = 1) (c : ℝ) (hc : ∀ q, cosetOrbit B p h q ∈ S → ‖W q‖ ≤ c)
    (b : ℝ) (hs : ∀ x, x ∉ S → f x = 0) (hb : ∀ x, ‖f x‖ ≤ b) (q : LeftQuotient H) :
    ‖weightedOrbit B p h ω f q * (W q : ℂ)‖ ≤ ‖weightedOrbit B p h ω φ q‖ * |c| * b := by
  have hb0 := (norm_nonneg _).trans (hb 1)
  induction q using Quotient.inductionOn with
  | h x =>
    unfold weightedOrbit
    split
    · rw [descend_mk, descend_mk]
      by_cases hx : B.conj x p ∈ S
      · rw [hφ _ hx, mul_one, norm_mul, norm_mul, Complex.norm_real, mul_right_comm _ |c|]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
          ((hc (Quotient.mk _ x) hx).trans (le_abs_self _)) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) hb0)
      · rw [hs _ hx, mul_zero, zero_mul, norm_zero]
        positivity
    · simp

end Orbit

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M} {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (D : ParabolicHeights θ τ I V) (dV : Measure V) [dV.IsAddHaarMeasure]
  {p : rationalPoints M} (J : D.Jordan p) (C : PointCentralizer θ (D.point p))
  (hs : D.EquisingularAt C) {dg : Measure (rationalPoints G)}
  (m : OrbitMeasure dg (neutralPoints C.i)) (ω : rationalPoints G →* ℂˣ)

omit [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem invariant (z : rationalPoints M) (x : rationalPoints G) :
    D.centralizerWeight dV C hs (Quotient.mk _ ((D.parabolic D.base).chart.i z * x)) =
      D.centralizerWeight dV C hs (Quotient.mk _ x) := by
  have ht : (fun i => -D.height i ((D.parabolic D.base).chart.i z * x)) =
      fun i => -D.project (localHeight M z).toAdd + -D.height i x := by
    funext i
    rw [D.height_levi_mul, neg_add]
  rw [ParabolicHeights.centralizerWeight, descend_mk, descend_mk, ht, arthurWeight_add_const]

variable [IsAffineHom G.X.hom]

/-- Uniform control of the weight over a compact subset in the orbit target. -/
theorem weight_bound [CharZero F] (S : Set (rationalPoints G)) (hS : IsCompact S) :
    ∃ c : ℝ, ∀ q, cosetOrbit (rationalTwist θ) (D.point p)
      (schemeCentralizer G θ (D.point p) C.Z C.i C.represents).2.1 q ∈ S →
        ‖D.centralizerWeight dV C hs q‖ ≤ c := by
  obtain ⟨K, hK, hcover⟩ := (equisingularSupport D C hs).1 S hS
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn
    (D.isLocallyConstant_arthurWeight dV).continuous.continuousOn
  refine ⟨c, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h x =>
    intro hx
    obtain ⟨z, g, hg, rfl⟩ := hcover.self_of_nhds x hx
    rw [invariant D dV C hs z g]
    exact hc g hg

omit [LocallyOfFiniteType M.X.hom] in
/-- The quotient measure changes by the ratio of the two Haar scalars. -/
theorem scaling {dg' : Measure (rationalPoints G)} (m' : OrbitMeasure dg' (neutralPoints C.i))
    (c d : ℝ≥0) (hd : 0 < d) (hg : dg' = c • dg) (hh : m'.dh = d • m.dh)
    (f : SchwartzBruhat (rationalPoints G)) :
    D.equisingularJ dV J C hs m' ω f =
      (((c : ℝ) / (d : ℝ) : ℝ) : ℂ) * D.equisingularJ dV J C hs m ω f := by
  have h := IsCompatible.smul_eq_smul m.closed m.compat m'.compat hg hh
  have h' := congrArg (fun n => ∫ q, D.centralizerDensity dV C hs ω f q ∂n) h
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at h'
  have hd' : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold ParabolicHeights.equisingularJ
  rw [Complex.ofReal_div, mul_left_comm, div_mul_eq_mul_div, ← h', mul_div_cancel_left₀ _ hd']

omit [LocallyOfFiniteType M.X.hom] in
/-- The action of the full rational centralizer preserves the weight and measure. -/
theorem vanishes [dg.IsHaarMeasure] (z : rationalPoints M) (hz : (rationalTwist τ).conj z p = p)
    (hw : ω ((D.parabolic D.base).chart.i z) ≠ 1) (f : SchwartzBruhat (rationalPoints G)) :
    D.equisingularJ dV J C hs m ω f = 0 := by
  let i := (D.parabolic D.base).chart.i
  have he : (rationalTwist θ).conj (i z) (D.point p) = D.point p := by
    unfold ParabolicHeights.point
    rw [← (D.parabolic D.base).j_conj, hz]
  have h := ArthurVanishing.centralizer_action C (MonoidHom.id _) (i z) he
  simp only [Subgroup.map_id, MonoidHom.id_apply] at h
  let g : Subgroup.normalizer (neutralPoints C.i : Set (rationalPoints G)) := ⟨i z, h.1⟩
  have hc : (ω (i z) : ℂ) ≠ 1 := fun h => hw (Units.ext h)
  unfold ParabolicHeights.equisingularJ
  apply mul_eq_zero_of_right
  apply ArthurVanishing.integral_eq_zero g m h.2 _ _ hc
  intro x
  unfold ParabolicHeights.centralizerDensity
  rw [invariant D dV C hs z x]
  by_cases hker : neutralPoints C.i ≤ ω.ker
  · rw [weightedOrbit, dite_eq_left hker, descend_mk, descend_mk]
    change (ω (i z * x) : ℂ) * f ((rationalTwist θ).conj (i z * x) _) * _ = _
    rw [TwistedSpace.conj_mul, he, map_mul, Units.val_mul]
    simp only [mul_assoc]
  · rw [weightedOrbit, dite_eq_right hker]
    simp

variable [CharZero F]

/-- One integrable majorant controls every bounded test on a fixed compact support. -/
theorem majorant (hint : ∀ f : SchwartzBruhat (rationalPoints G),
    Integrable (weightedOrbit (rationalTwist θ) (D.point p)
      (schemeCentralizer G θ (D.point p) C.Z C.i C.represents).2.1 ω f) m.ν)
    (S : Set (rationalPoints G)) (hS : IsCompact S) :
    ∃ u : LeftQuotient (neutralPoints C.i) → ℝ, Integrable u m.ν ∧
      ∀ (f : SchwartzBruhat (rationalPoints G)) (b : ℝ), (∀ x, x ∉ S → f x = 0) →
        (∀ x, ‖f x‖ ≤ b) → ∀ q, ‖D.centralizerDensity dV C hs ω f q‖ ≤ u q * b := by
  obtain ⟨φ, hφ⟩ := cutoff _ D.openCompact (D.parabolic D.base).chart.compact S hS
  obtain ⟨c, hc⟩ := weight_bound D dV C hs S hS
  exact ⟨_, (hint φ).norm.mul_const |c|, fun f b hf hb =>
    compare _ _ _ ω f (D.centralizerWeight dV C hs) φ hφ c hc b hf hb⟩

/-- Integrability transfers from the orbital integral without the parabolic weight. -/
theorem integrable (hω : Continuous (fun g => (ω g : ℂ)))
    (hint : ∀ f : SchwartzBruhat (rationalPoints G),
      Integrable (weightedOrbit (rationalTwist θ) (D.point p)
        (schemeCentralizer G θ (D.point p) C.Z C.i C.represents).2.1 ω f) m.ν)
    (f : SchwartzBruhat (rationalPoints G)) :
    Integrable (D.centralizerDensity dV C hs ω f) m.ν := by
  let S := tsupport (f : rationalPoints G → ℂ)
  have hS : IsCompact S := f.hasCompactSupport
  obtain ⟨u, hu, hub⟩ := majorant D dV C hs m ω hint S hS
  obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn f.continuous.continuousOn
  have h : ∀ x, x ∉ S → f x = 0 := fun _ hx => image_eq_zero_of_notMem_tsupport hx
  have hb' (x) : ‖f x‖ ≤ |b| := by
    by_cases hx : x ∈ S
    · exact (hb x hx).trans (le_abs_self b)
    · rw [h x hx, norm_zero]; exact abs_nonneg _
  have hw : Continuous (D.centralizerWeight dV C hs) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact (D.isLocallyConstant_arthurWeight dV).continuous
  have ho := continuous_orbit (rationalTwist θ) (D.point p)
    (schemeCentralizer G θ (D.point p) C.Z C.i C.represents).2.1 ω f
    (D.parabolic D.base).chart.ambient hω
  exact (hu.mul_const |b|).mono' (ho.mul (Complex.continuous_ofReal.comp hw)).aestronglyMeasurable
    (Eventually.of_forall (hub f |b| h hb'))

end EquisingularJBounds

open EquisingularJBounds

set_option maxHeartbeats 1000000 in
/-- Analytic reduction for the weighted orbital integral at an equisingular point. -/
theorem equisingularJBounds : EquisingularJBoundsStatement.{u,v,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ θ τ I _ V _ _ _ _ _ D dV _ p J C hs dg _ m ω hω
  let L := D.parabolic D.base
  let h := (schemeCentralizer G θ (D.point p) C.Z C.i C.represents).2.1
  refine ⟨weight_bound D dV C hs, ?_, ?_, ?_⟩
  · intro dg' _ m' c d hd hg hh f
    exact scaling D dV J C hs m ω m' c d hd hg hh f
  · rintro ⟨z, hz, hw⟩
    exact vanishes D dV J C hs m ω z hz hw
  intro hc
  have hint : ∀ f : SchwartzBruhat (rationalPoints G),
      Integrable (weightedOrbit (rationalTwist θ) (D.point p) h ω f) m.ν := by
    rcases hc with ht | hi | hf
    · let S : SemisimpleModel θ (D.point p) := ⟨ht, C.Z, C.i, C.represents⟩
      have hp := semisimpleOrbitProper G L.reductive θ L.finiteOrder (D.point p) S h
      exact weightedIntegrable _ _ _ h hp dg m ω hω
    · exact hi
    · exact fun f => integrable_of_finite _ _ h ω f m.ν L.chart.ambient hω hf
  have hi := EquisingularJBounds.integrable D dV C hs m ω hω hint
  refine ⟨hi, ?_, ?_⟩
  · let R : SchwartzBruhat (rationalPoints G) →ₗ[ℂ] (LeftQuotient (neutralPoints C.i) → ℂ) :=
      (LinearMap.mulRight ℂ (fun q => (D.centralizerWeight dV C hs q : ℂ))).comp
        (weightedRestriction (rationalTwist θ) (D.point p) h ω)
    have hR : ∀ f, Integrable (R f) m.ν := hi
    exact ⟨sqrtDiscriminant θ (D.point J.s) • integrateForms m.ν R hR, fun f => rfl⟩
  · intro S hS
    obtain ⟨u, hu, hub⟩ := majorant D dV C hs m ω hint S hS
    refine ⟨‖(sqrtDiscriminant θ (D.point J.s) : ℂ)‖ * ∫ q, u q ∂m.ν, ?_⟩
    intro f b hf hb
    rw [ParabolicHeights.equisingularJ, norm_mul, mul_assoc, ← integral_mul_const]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hu.mul_const b)
      (Eventually.of_forall (hub f b hf hb))) (norm_nonneg _)

end Langlands.TraceFormula.Local

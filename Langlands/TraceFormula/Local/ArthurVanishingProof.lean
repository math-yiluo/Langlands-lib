import Langlands.TraceFormula.Local.ArthurVanishingStatement
import Langlands.TraceFormula.Local.ArthurApproachProof
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Group.HaarModulus
import Langlands.GroupScheme.IdentityComponentRationalQuotient
import Mathlib.Topology.Metrizable.Urysohn

/-! # The full centralizer obstruction for Arthur's sum -/

noncomputable section
set_option autoImplicit false

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HaarModulus
open QuotientIntegration HarmonicAnalysis GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

namespace ArthurVanishing

section Quotient

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {H : Subgroup A} (z : Subgroup.normalizer (H : Set A))

/-- A normalizer element acts on `H \ A` by sending `Hx` to `H(zx)`. -/
def translate : LeftQuotient H ≃ₜ LeftQuotient H :=
  Homeomorph.Quotient.congr (Homeomorph.mulLeft z.val) (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ H ↔ (z.val * y) * (z.val * x)⁻¹ ∈ H
    rw [mul_inv_rev, ← mul_assoc, mul_assoc z.val y]
    exact Subgroup.mem_normalizer_iff.mp z.property _)

@[simp] theorem translate_mk (x : A) :
    translate z (Quotient.mk _ x) = Quotient.mk _ (z.val * x) := rfl

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [LocallyCompactSpace A] [T2Space A] {dg : Measure A} (m : OrbitMeasure dg H)

open MeasureTheory.Measure in
/-- Conjugation by `z` preserves the two-sided Haar measure on `H` when a
positive power of `z` belongs to `H`. -/
theorem preserves_subgroup (hz : ∃ n : ℕ, 0 < n ∧ z.val ^ n ∈ H) :
    m.dh.map (normalizerConj H z) = m.dh := by
  have : LocallyCompactSpace H := m.closed.locallyCompactSpace
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace H := inferInstance
  have : m.dh.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨n, hn, hnz⟩ := hz
  let h : H := ⟨z.val ^ n, hnz⟩
  have he : ⇑(normalizerConj H (z ^ n)) = (· * h⁻¹) ∘ (h * ·) := by
    funext x
    apply Subtype.ext
    rfl
  have hmap : m.dh.map (normalizerConj H (z ^ n)) = m.dh := by
    rw [he, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  have hp (k : ℕ) : mulEquivHaarChar (normalizerConj H (z ^ k)) =
      mulEquivHaarChar (normalizerConj H z) ^ k := by
    induction k with
    | zero => rw [pow_zero, normalizerConj_one, mulEquivHaarChar_refl, pow_zero]
    | succ k ih =>
      rw [pow_succ, normalizerConj_mul, mulEquivHaarChar_trans, ih, pow_succ, mul_comm]
  have hpow : mulEquivHaarChar (normalizerConj H z) ^ n = 1 := by
    rw [← hp n, mulEquivHaarChar_eq m.dh]
    simp only [hmap, haarScalarFactor_self]
  have heq := (pow_eq_one_iff_of_nonneg (mulEquivHaarChar_pos _).le hn.ne').mp hpow
  simpa only [heq, one_smul] using mulEquivHaarChar_smul_map m.dh (normalizerConj H z)

/-- Averaging over `H` intertwines the two translations by `z`. -/
theorem average_translate (hz : ∃ n : ℕ, 0 < n ∧ z.val ^ n ∈ H) (f : A → ℂ)
    (q : LeftQuotient H) :
    quotientAverage H m.dh f (translate z q) =
      quotientAverage H m.dh (fun x => f (z.val * x)) q := by
  induction q using Quotient.inductionOn with
  | h x =>
    rw [translate_mk, quotientAverage_mk, quotientAverage_mk]
    calc
      (∫ h : H, f (h.val * (z.val * x)) ∂m.dh) =
          ∫ h : H, f (h.val * (z.val * x)) ∂m.dh.map (normalizerConj H z) := by
            rw [preserves_subgroup z m hz]
      _ = ∫ h : H, f ((normalizerConj H z h).val * (z.val * x)) ∂m.dh :=
        integral_map_equiv (normalizerConj H z).toHomeomorph.toMeasurableEquiv _
      _ = _ := by simp only [normalizerConj_apply, mul_assoc, inv_mul_cancel_left]

/-- A finite-order action modulo the subgroup preserves the quotient measure. -/
theorem preserves_quotient [dg.IsHaarMeasure] (hz : ∃ n : ℕ, 0 < n ∧ z.val ^ n ∈ H) :
    m.ν.map (translate z) = m.ν := by
  let e := translate z
  apply IsCompatible.unique m.closed _ m.compat
  refine ⟨(Measure.map_ne_zero_iff e.continuous.measurable.aemeasurable).2 m.compat.nonzero,
    ?_, ?_, ?_, ?_⟩
  · have := m.compat.regular
    exact Measure.Regular.map e
  · intro g
    refine ⟨(rightTranslate H g).continuous.measurable, ?_⟩
    have hc : (rightTranslate H g) ∘ e = e ∘ (rightTranslate H g) := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => simp only [Function.comp_apply, e, translate_mk, rightTranslate_mk, mul_assoc]
    rw [Measure.map_map (rightTranslate H g).continuous.measurable e.continuous.measurable,
      hc, ← Measure.map_map e.continuous.measurable (rightTranslate H g).continuous.measurable,
      (m.compat.right_invariant g).map_eq]
  · intro f hf hfc
    apply (integrable_map_equiv e.toMeasurableEquiv _).2
    change Integrable (fun q => quotientAverage H m.dh f (translate z q)) m.ν
    simp_rw [average_translate z m hz]
    exact m.compat.averaging_integrable (f ∘ Homeomorph.mulLeft z.val)
      (hf.comp (Homeomorph.mulLeft z.val).continuous)
      (hfc.comp_isClosedEmbedding (Homeomorph.mulLeft z.val).isClosedEmbedding)
  · intro f hf hfc
    rw [show (∫ q, quotientAverage H m.dh f q ∂m.ν.map e) =
        ∫ q, quotientAverage H m.dh f (translate z q) ∂m.ν from
          integral_map_equiv e.toMeasurableEquiv _]
    simp_rw [average_translate z m hz]
    exact (m.compat.integral_formula (f ∘ Homeomorph.mulLeft z.val)
      (hf.comp (Homeomorph.mulLeft z.val).continuous)
      (hfc.comp_isClosedEmbedding (Homeomorph.mulLeft z.val).isClosedEmbedding)).trans
        (integral_mul_left_eq_self f z.val)

/-- A nontrivial eigenvalue for this translation forces the quotient integral to vanish. -/
theorem integral_eq_zero [dg.IsHaarMeasure] (hz : ∃ n : ℕ, 0 < n ∧ z.val ^ n ∈ H)
    (f : LeftQuotient H → ℂ) (c : ℂ) (hc : c ≠ 1)
    (he : ∀ x : A, f (Quotient.mk _ (z.val * x)) = c * f (Quotient.mk _ x)) :
    (∫ q, f q ∂m.ν) = 0 := by
  have h : (∫ q, f q ∂m.ν) = c * ∫ q, f q ∂m.ν := by
    calc
      _ = ∫ q, f q ∂m.ν.map (translate z) := by rw [preserves_quotient z m hz]
      _ = ∫ q, f (translate z q) ∂m.ν := integral_map_equiv (translate z).toMeasurableEquiv _
      _ = ∫ q, c * f q ∂m.ν := by
        congr 1
        funext q
        exact Quotient.inductionOn q he
      _ = _ := integral_const_mul _ _
  exact (mul_eq_zero.mp (show (c - 1) * (∫ q, f q ∂m.ν) = 0 by
    rw [sub_mul, one_mul, ← h, sub_self])).resolve_left (sub_ne_zero.mpr hc)

end Quotient

open IdentityComponent

set_option maxHeartbeats 700000

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {τ : M ≅ M}

/-- The image of a full centralizer element normalizes the image of the
neutral rational points and has a positive power in that image. -/
theorem centralizer_action {p : rationalPoints M} (C : PointCentralizer τ p)
    (i : rationalPoints M →* rationalPoints G) (z : rationalPoints M)
    (hz : (rationalTwist τ).conj z p = p) :
    i z ∈ Subgroup.normalizer ((neutralPoints C.i).map i : Set (rationalPoints G)) ∧
    ∃ n : ℕ, 0 < n ∧ (i z) ^ n ∈ (neutralPoints C.i).map i := by
  have he : neutralPoints C.i = (rationalIdentitySubgroup C.Z).map (rationalPoints.map C.i) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨rationalPoints.map (identityComponentι C.Z) x, ⟨x, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  have hmem : z ∈ (rationalPoints.map C.i).range := by
    rw [(schemeCentralizer M τ p C.Z C.i C.represents).1]
    exact hz
  obtain ⟨x, rfl⟩ := hmem
  rw [he, Subgroup.map_map]
  let j := i.comp (rationalPoints.map C.i)
  constructor
  · refine (rationalIdentitySubgroup C.Z).le_normalizer_map j ?_
    refine ⟨x, ?_, rfl⟩
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top _
  · refine ⟨positivePowerExponent C.Z x, positivePowerExponent_pos C.Z x, ?_⟩
    refine ⟨x ^ positivePowerExponent C.Z x, ?_, map_pow j _ _⟩
    exact ⟨positivePowerPoint C.Z x, positivePowerPoint_inclusion C.Z x⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
  {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
  {p : rationalPoints M} (C : PointCentralizer τ p)
  (ω : rationalPoints G →* ℂˣ) {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
  (m : OrbitMeasure dg (X.stabilizer C)) (f : SchwartzBruhat (rationalPoints G))

omit [LocallyOfFiniteType M.X.hom] in
/-- Cancellation holds separately for each Levi space at every torus parameter. -/
theorem density_integral (z : rationalPoints M) (hz : (rationalTwist τ).conj z p = p)
    (hw : ω ((X.A.parabolic X.A.base).chart.i z) ≠ 1)
    (t : Torus F T) (L : leviSpaces R a) :
    (∫ q, X.density ω C f t L q ∂m.ν) = 0 := by
  let i := (X.A.parabolic X.A.base).chart.i
  obtain ⟨hn, hp⟩ := centralizer_action C i.toMonoidHom z hz
  let g : Subgroup.normalizer (X.stabilizer C : Set (rationalPoints G)) := ⟨i z, hn⟩
  have hc : (ω (i z) : ℂ) ≠ 1 := fun h => hw (Units.ext h)
  apply integral_eq_zero g m hp _ _ hc
  intro x
  have he : (rationalTwist θ).conj (i z) (X.A.point (X.cen t * p)) = X.A.point (X.cen t * p) := by
    rw [← X.point_conj, X.conj_cen_mul, hz]
  have hq : X.quotientWeight C L (Quotient.mk _ (g.val * x)) =
      X.quotientWeight C L (Quotient.mk _ x) := X.weight_mul L z x
  unfold ArthurData.density
  rw [hq]
  by_cases h : X.stabilizer C ≤ ω.ker
  · rw [weightedOrbit, dite_eq_left h, descend_mk, descend_mk]
    change (ω (i z * x) : ℂ) * f ((rationalTwist θ).conj (i z * x) _) * _ = _
    rw [TwistedSpace.conj_mul, he, map_mul, Units.val_mul]
    simp only [mul_assoc]
  · rw [weightedOrbit, dite_eq_right h]
    simp

end ArthurVanishing

/-- A nontrivial character on the full rational Levi centralizer kills
every summand of the perturbation formula. If every nonzero restricted root
has nonzero character, the limit also vanishes. -/
theorem arthurVanishing : ArthurVanishingStatement.{u,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ θ τ E _ _ _ _ _ R a T _ X p J C ω h Q dg _ m f
  obtain ⟨z, hz, hw⟩ := h
  have hzero (t) : X.arthurSum J Q C m ω f t = 0 := by
    apply Finset.sum_eq_zero
    intro L _
    rw [ArthurData.perturbedJ, ArthurVanishing.density_integral X C ω m f z hz hw,
      mul_zero, mul_zero]
  refine ⟨hzero, fun hχ => ?_⟩
  have := arthurApproach (F := F) R a X.χ hχ
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hzero t).symm)

end Langlands.TraceFormula.Local

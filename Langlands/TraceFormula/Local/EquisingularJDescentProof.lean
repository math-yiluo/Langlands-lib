import Langlands.TraceFormula.Local.EquisingularJDescentStatement
import Langlands.Analysis.Local.QuotientTopology
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.GroupScheme.Rational.UnipotentPowerPolynomial
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.Topology.Algebra.Group.Matrix
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.SpecMatrix
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.GroupScheme.Torus.MultiplicativeTypeSemisimplePointsProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Semisimple descent for twisted orbital mass -/

noncomputable section
set_option autoImplicit false

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj ENNReal Pointwise

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

namespace OrbitalMass

section Majorants

open MeasureTheory.Measure

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {H Z : Subgroup G}
  {dg : Measure G} [dg.IsHaarMeasure]

/-- A set is majorized if the subgroup average of an integrable
nonnegative function dominates its indicator. -/
def Majorized {A L : Type u} [Group A] [Group L] [MeasurableSpace A] [MeasurableSpace L]
    (da : Measure A) (dl : Measure L) (i : L →* A) (B : Set A) : Prop :=
  ∃ b : A → ℝ≥0∞, Measurable b ∧ (∫⁻ x, b x ∂da) ≠ ⊤ ∧
    ∀ x ∈ B, 1 ≤ ∫⁻ l, b (i l * x) ∂dl

theorem majorized_of_lower {A L : Type u} [Group A] [Group L]
    [MeasurableSpace A] [MeasurableSpace L] [MeasurableMul₂ A]
    {da : Measure A} {dl : Measure L} {i : L →* A} (hi : Measurable i)
    {B : Set A} {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (f : A → ℝ≥0∞) (hf : Measurable f) (hfin : (∫⁻ x, f x ∂da) ≠ ⊤)
    (hb : ∀ x ∈ B, c ≤ ∫⁻ l, f (i l * x) ∂dl) : Majorized da dl i B := by
  refine ⟨fun x => c⁻¹ * f x, measurable_const.mul hf, ?_, fun x hx => ?_⟩
  · rw [lintegral_const_mul _ hf]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc) hfin
  · change 1 ≤ ∫⁻ l, c⁻¹ * f (i l * x) ∂dl
    rw [lintegral_const_mul _ (show Measurable fun l => f (i l * x) from hf.comp (hi.mul_const x))]
    exact (ENNReal.inv_mul_cancel hc hc').symm.le.trans (mul_le_mul_right (hb x hx) _)

theorem majorized_iff (m : OrbitMeasure dg Z) (B : Set (LeftQuotient Z))
    (hB : MeasurableSet B) :
    Majorized dg m.dh Z.subtype (leftQuotientMap Z ⁻¹' B) ↔ m.ν B ≠ ⊤ := by
  have hq := (leftQuotient_isOpenQuotientMap Z).continuous.measurable
  constructor
  · rintro ⟨b, hb, hfin, h⟩
    rw [m.compat.lintegral_eq_lintegral_quotientAverageENNReal m.closed b hb] at hfin
    rw [← lintegral_indicator_one hB]
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun q => ?_)
    by_cases hqB : q ∈ B
    · rw [Set.indicator_of_mem hqB]
      induction q using Quotient.inductionOn with
      | h g => exact h g hqB
    · rw [Set.indicator_of_notMem hqB]
      exact zero_le
  · intro hfin
    obtain ⟨w, _, hw, _⟩ := exists_continuous_isNormalizingFunction Z m.closed m.dh
    let f := (leftQuotientMap Z ⁻¹' B).indicator (fun g => (w g : ℝ≥0∞))
    have hf : Measurable f := hw.measurable.indicator (hq hB)
    have he (g : G) : (∫⁻ z : Z, f (z.val * g) ∂m.dh) =
        B.indicator 1 (leftQuotientMap Z g) := by
      have hmk (z : Z) : leftQuotientMap Z (z.val * g) = leftQuotientMap Z g := by
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        rw [mul_inv_rev, mul_inv_cancel_left]
        exact Z.inv_mem z.property
      by_cases hg : leftQuotientMap Z g ∈ B
      · rw [Set.indicator_of_mem hg]
        refine (lintegral_congr fun z => Set.indicator_of_mem ?_ _).trans
          (hw.lintegral_eq_one g)
        exact Set.mem_preimage.mpr (by rwa [hmk])
      · rw [Set.indicator_of_notMem hg]
        have hzero (z : Z) : f (z.val * g) = 0 :=
          Set.indicator_of_notMem (by simpa only [Set.mem_preimage, hmk] using hg) _
        simp only [hzero, lintegral_zero]
    refine ⟨f, hf, ?_, fun g hg => ?_⟩
    · rw [m.compat.lintegral_eq_lintegral_quotientAverageENNReal m.closed f hf]
      have e : quotientAverageENNReal Z m.dh f = B.indicator 1 := by
        funext q
        induction q using Quotient.inductionOn with
        | h g => exact he g
      rwa [e, lintegral_indicator_one hB]
    · change 1 ≤ ∫⁻ z : Z, f (z.val * g) ∂m.dh
      rw [he, Set.indicator_of_mem (show leftQuotientMap Z g ∈ B from hg)]
      exact le_rfl

variable (hle : Z ≤ H) (m : OrbitMeasure dg Z) (dh : Measure H) [dh.IsHaarMeasure]

theorem convolve (hH : IsClosed (H : Set G)) (K : Set G) (hK : IsCompact K)
    (B : Set G) (h : Majorized dh m.dh (Subgroup.inclusion hle)
      {h : H | ∃ k ∈ K, h.val * k ∈ B})
    (V : Set H) (hV : IsCompact V) (hV₁ : V ∈ 𝓝 1)
    (hc : ∀ g ∈ B, ∃ y : H, ∀ v ∈ V, (↑(y * v) : G)⁻¹ * g ∈ K) :
    Majorized dg m.dh Z.subtype B := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : LocallyCompactSpace Z := m.closed.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  obtain ⟨b, hb, hfin, hmajor⟩ := h
  let φ := K.indicator (1 : G → ℝ≥0∞)
  have hφ : Measurable φ := measurable_one.indicator hK.measurableSet
  let f := fun g : G => ∫⁻ y : H, b y * φ (y.val⁻¹ * g) ∂dh
  have hm : Measurable (fun p : G × H => b p.2 * φ (p.2.val⁻¹ * p.1)) :=
    (hb.comp measurable_snd).mul
      (hφ.comp ((measurable_subtype_coe.comp measurable_snd).inv.mul measurable_fst))
  refine majorized_of_lower (i := Z.subtype) measurable_subtype_coe
    (measure_pos_of_mem_nhds dh hV₁).ne' hV.measure_lt_top.ne f
    hm.lintegral_prod_right' ?_ ?_
  · unfold f
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hi (y : H) : (∫⁻ g, b y * φ (y.val⁻¹ * g) ∂dg) = b y * dg K := by
      rw [lintegral_const_mul _ (show Measurable fun g => φ (y.val⁻¹ * g)
          from hφ.comp (measurable_const.mul measurable_id)),
        lintegral_mul_left_eq_self]
      exact congrArg (b y * ·) (lintegral_indicator_one hK.measurableSet)
    simp only [hi, lintegral_mul_const _ hb]
    exact ENNReal.mul_ne_top hfin hK.measure_lt_top.ne
  · intro g hg
    obtain ⟨y, hy⟩ := hc g hg
    have hi (l : Z) : f (l.val * g) =
        ∫⁻ v, b (Subgroup.inclusion hle l * (y * v)) *
          φ ((↑(y * v) : G)⁻¹ * g) ∂dh := by
      unfold f
      rw [← lintegral_mul_left_eq_self _ (Subgroup.inclusion hle l * y)]
      refine lintegral_congr fun v => ?_
      rw [mul_assoc, Subgroup.coe_mul, Subgroup.coe_inclusion, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]
    change dh V ≤ ∫⁻ l : Z, f (l.val * g) ∂m.dh
    simp only [hi]
    have hm' : Measurable (fun p : Z × H =>
        b (Subgroup.inclusion hle p.1 * (y * p.2)) *
        φ ((↑(y * p.2) : G)⁻¹ * g)) := by
      have hi : Continuous (Subgroup.inclusion hle) :=
        continuous_subtype_val.subtype_mk _
      exact (hb.comp ((hi.comp continuous_fst).mul
        (continuous_const.mul continuous_snd)).measurable).mul
          (hφ.comp ((continuous_subtype_val.comp
            (continuous_const.mul continuous_snd)).inv.mul_const _).measurable)
    rw [lintegral_lintegral_swap hm'.aemeasurable, ← lintegral_indicator_one hV.measurableSet]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ V
    · have he : φ ((↑(y * v) : G)⁻¹ * g) = 1 := Set.indicator_of_mem (hy v hv) _
      rw [Set.indicator_of_mem hv]
      simp only [he, mul_one]
      exact hmajor (y * v) ⟨_, hy v hv, by rw [mul_inv_cancel_left]; exact hg⟩
    · rw [Set.indicator_of_notMem hv]
      exact zero_le

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem slice_bound (K : Set G) (g : G) :
    (∫⁻ y : H, K.indicator (1 : G → ℝ≥0∞) (y.val⁻¹ * g) ∂dh) ≤
      dh (H.subtype ⁻¹' (K * K⁻¹)) := by
  by_cases he : ∃ y : H, y.val⁻¹ * g ∈ K
  · obtain ⟨y, hy⟩ := he
    rw [← lintegral_mul_left_eq_self _ y]
    refine le_trans (lintegral_mono ?_) (lintegral_indicator_one_le _)
    intro v
    dsimp only
    by_cases hv : (↑(y * v) : G)⁻¹ * g ∈ K
    · have hv' : v ∈ H.subtype ⁻¹' (K * K⁻¹) := by
        exact ⟨_, hy, _, Set.inv_mem_inv.mpr hv, by
          rw [Subgroup.coe_mul, Subgroup.subtype_apply]
          group⟩
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
      exact le_rfl
    · rw [Set.indicator_of_notMem hv]
      exact zero_le
  · push Not at he
    simp only [fun y => Set.indicator_of_notMem (he y) (1 : G → ℝ≥0∞), lintegral_zero,
      zero_le]

include hle in
theorem restrict_average (hH : IsClosed (H : Set G)) (K : Set G) (hK : IsCompact K)
    (hK₁ : K ∈ 𝓝 1) (B : Set H)
    (h : Majorized dg m.dh Z.subtype ((H.subtype '' B) * K)) :
    Majorized dh m.dh (Subgroup.inclusion hle) B := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : LocallyCompactSpace Z := m.closed.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  obtain ⟨f, hf, hfin, hmajor⟩ := h
  let φ := K.indicator (1 : G → ℝ≥0∞)
  have hφ : Measurable φ := measurable_one.indicator hK.measurableSet
  let b := fun y : H => ∫⁻ g, f (y.val * g) * φ g ∂dg
  have hm : Measurable (fun p : H × G => f (p.1.val * p.2) * φ p.2) :=
    (hf.comp ((measurable_subtype_coe.comp measurable_fst).mul measurable_snd)).mul
      (hφ.comp measurable_snd)
  have hi : Continuous (Subgroup.inclusion hle) := continuous_subtype_val.subtype_mk _
  refine majorized_of_lower hi.measurable (measure_pos_of_mem_nhds dg hK₁).ne'
    hK.measure_lt_top.ne b hm.lintegral_prod_right' ?_ ?_
  · let D := H.subtype ⁻¹' (K * K⁻¹)
    have hD : IsCompact D := hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.mul hK.inv)
    have he (y : H) : b y = ∫⁻ g, f g * φ (y.val⁻¹ * g) ∂dg := by
      unfold b
      rw [← lintegral_mul_left_eq_self _ y.val⁻¹]
      simp only [mul_inv_cancel_left]
    have hm' : Measurable fun p : H × G => f p.2 * φ (p.1.val⁻¹ * p.2) :=
      (hf.comp measurable_snd).mul
        (hφ.comp ((measurable_subtype_coe.comp measurable_fst).inv.mul measurable_snd))
    simp only [he]
    rw [lintegral_lintegral_swap hm'.aemeasurable]
    have hD' : dh D ≠ ⊤ := hD.measure_lt_top.ne
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin hD') ?_
    rw [← lintegral_mul_const _ hf]
    refine lintegral_mono fun g => ?_
    rw [lintegral_const_mul _ (show Measurable fun y : H => φ (y.val⁻¹ * g)
      from hφ.comp (measurable_subtype_coe.inv.mul_const g))]
    exact mul_le_mul_right (slice_bound dh K g) _
  · intro y hy
    change dg K ≤ ∫⁻ l : Z, ∫⁻ g, f (l.val * y.val * g) * φ g ∂dg ∂m.dh
    have hm' : Measurable fun p : Z × G => f (p.1.val * y.val * p.2) * φ p.2 :=
      (hf.comp (((measurable_subtype_coe.comp measurable_fst).mul_const y.val).mul
        measurable_snd)).mul (hφ.comp measurable_snd)
    rw [lintegral_lintegral_swap hm'.aemeasurable, ← lintegral_indicator_one hK.measurableSet]
    refine lintegral_mono fun g => ?_
    by_cases hg : g ∈ K
    · have he : φ g = 1 := Set.indicator_of_mem hg _
      rw [Set.indicator_of_mem hg]
      simp only [he, mul_one, mul_assoc]
      exact hmajor (y.val * g) ⟨_, ⟨y, hy, rfl⟩, _, hg, rfl⟩
    · rw [Set.indicator_of_notMem hg]
      exact zero_le

theorem Majorized.mono {A L : Type u} [Group A] [Group L] [MeasurableSpace A]
    [MeasurableSpace L] {da : Measure A} {dl : Measure L} {i : L →* A}
    {B C : Set A} (h : Majorized da dl i B) (hc : C ⊆ B) : Majorized da dl i C := by
  obtain ⟨b, hb, hfin, h⟩ := h
  exact ⟨b, hb, hfin, fun x hx => h x (hc hx)⟩

theorem mass_iff (hH : IsClosed (H : Set G)) (σ : G ≃* G) (hσ : Continuous σ)
    (s z : G) (hs : H ≤ (TwistedSpace.ofAut σ).centralizer s)
    (hp : Z ≤ (TwistedSpace.ofAut σ).centralizer (z * s))
    (hc : ∀ S : Set G, IsCompact S → ∃ K : Set G, IsCompact K ∧
      ∀ g, g⁻¹ * (z * s) * σ g ∈ S → ∃ y : H, y.val⁻¹ * g ∈ K) :
    (∀ S : Set G, IsCompact S →
      m.ν (cosetOrbit (TwistedSpace.ofAut σ) (z * s) hp ⁻¹' S) ≠ ⊤) ↔
    (∀ T : Set G, IsCompact T →
      Majorized dh m.dh (Subgroup.inclusion hle) {y : H | y.val⁻¹ * z * y.val ∈ T}) := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have hπ : Continuous (cosetOrbit (TwistedSpace.ofAut σ) (z * s) hp) := by
    apply (leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff.mpr
    exact (continuous_inv.mul continuous_const).mul hσ
  have hiff (S : Set G) (hS : IsCompact S) :
      Majorized dg m.dh Z.subtype {g : G | g⁻¹ * (z * s) * σ g ∈ S} ↔
      m.ν (cosetOrbit (TwistedSpace.ofAut σ) (z * s) hp ⁻¹' S) ≠ ⊤ :=
    majorized_iff m _ (hπ.measurable hS.measurableSet)
  have he (y : H) (k : G) :
      (y.val * k)⁻¹ * (z * s) * σ (y.val * k) =
        k⁻¹ * (y.val⁻¹ * z * y.val) * s * σ k := by
    have hy : y.val⁻¹ * s * σ y.val = s := hs y.property
    rw [map_mul, mul_inv_rev]
    calc
      _ = k⁻¹ * (y.val⁻¹ * z * y.val) * (y.val⁻¹ * s * σ y.val) * σ k := by group
      _ = _ := by rw [hy]
  constructor
  · intro h T hT
    obtain ⟨K, hK, hK₁⟩ := exists_compact_mem_nhds (1 : G)
    refine restrict_average hle m dh hH K hK hK₁ _ ?_
    let S := K⁻¹ * T * {s} * (σ '' K)
    have hS : IsCompact S := ((hK.inv.mul hT).mul isCompact_singleton).mul (hK.image hσ)
    apply ((hiff S hS).mpr (h S hS)).mono
    rintro _ ⟨_, ⟨y, hy, rfl⟩, k, hk, rfl⟩
    change (y.val * k)⁻¹ * (z * s) * σ (y.val * k) ∈ S
    rw [he]
    exact ⟨_, ⟨_, ⟨_, Set.inv_mem_inv.mpr hk, _, hy, rfl⟩, s, rfl, rfl⟩,
      _, ⟨k, hk, rfl⟩, rfl⟩
  · intro h S hS
    obtain ⟨K, hK, hcov⟩ := hc S hS
    obtain ⟨V, hV, hV₁⟩ := exists_compact_mem_nhds (1 : H)
    let L := (H.subtype '' V)⁻¹ * K
    have hL : IsCompact L := (hV.image continuous_subtype_val).inv.mul hK
    refine (hiff S hS).mp (convolve hle m dh hH L hL _ ?_ V hV hV₁ ?_)
    · let T := L * S * (σ '' L)⁻¹ * {s⁻¹}
      have hT : IsCompact T := ((hL.mul hS).mul (hL.image hσ).inv).mul isCompact_singleton
      apply (h T hT).mono
      rintro y ⟨k, hk, hy⟩
      change (y.val * k)⁻¹ * (z * s) * σ (y.val * k) ∈ S at hy
      rw [he] at hy
      exact ⟨_, ⟨_, ⟨_, hk, _, hy, rfl⟩, (σ k)⁻¹, Set.inv_mem_inv.mpr ⟨k, hk, rfl⟩, rfl⟩,
        s⁻¹, rfl, by group⟩
    · intro g hg
      obtain ⟨y, hy⟩ := hcov g hg
      exact ⟨y, fun v hv => ⟨v.val⁻¹, Set.inv_mem_inv.mpr ⟨v, hv, rfl⟩, _, hy,
        by rw [Subgroup.coe_mul, mul_inv_rev, mul_assoc]⟩⟩

end Majorants

section Recovery

open GroupScheme.UnipotentMatrix

variable {K : Type u} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- In finite dimension the inverse of an ambient unit in a subalgebra
also belongs to the subalgebra. -/
theorem inverse_mem {R : Type u} [Ring R] [Algebra K R] [FiniteDimensional K R]
    (B : Subalgebra K R) (t : Rˣ) (ht : t.val ∈ B) : (t⁻¹).val ∈ B := by
  let L := LinearMap.mul K B (⟨t.val, ht⟩ : B)
  have hi : Function.Injective L := by
    intro x y h
    have e : t.val * x.val = t.val * y.val := congrArg Subtype.val h
    exact Subtype.ext (t.isUnit.mul_left_cancel e)
  obtain ⟨x, hx⟩ := (LinearMap.surjective_of_injective hi) 1
  have e : t.val * x.val = 1 := congrArg Subtype.val hx
  have e' : x.val = (t⁻¹).val := by
    rw [← Units.inv_mul_cancel_left t x.val, e, mul_one]
  exact e' ▸ x.property

/-- The semisimple part of a commuting Jordan decomposition lies in
any subalgebra containing the original matrix. -/
theorem semisimple_mem [PerfectField K] (B : Subalgebra K (Matrix κ κ K))
    {N S : Matrix κ κ K} (h : N + S ∈ B) (hc : Commute N S)
    (hn : IsNilpotent N) (hs : Module.End.IsSemisimple (Matrix.toLin' S)) : S ∈ B := by
  let e : Matrix κ κ K ≃ₐ[K] Module.End K (κ → K) := Matrix.toLinAlgEquiv'
  obtain ⟨n, hn', s, hs', hnil, hss, he⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := e (N + S))
  have hc' : Commute n s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs'
    (Algebra.commute_of_mem_adjoin_self hn').symm
  rw [map_add] at he
  have eq := (Module.End.isNilpotent_isSemisimple_unique (hn.map e)
    (show (e S).IsSemisimple from hs) hnil hss (hc.map e) hc' he).2
  have hle : Algebra.adjoin K {e (N + S)} ≤ B.comap e.symm.toAlgHom := by
    apply Algebra.adjoin_le
    rintro _ rfl
    change e.symm (e (N + S)) ∈ B
    rwa [e.symm_apply_apply]
  have hm : e.symm s ∈ B := hle hs'
  rwa [← eq, e.symm_apply_apply] at hm

/-- Unipotent root extraction by the finite binomial series, internal to
any subalgebra containing the product of a unipotent power and a commuting
invertible semisimple matrix. -/
theorem unipotent_mem [CharZero K] (B : Subalgebra K (Matrix κ κ K))
    {U : Matrix κ κ K} (T : (Matrix κ κ K)ˣ) {k : ℕ} (hk : 0 < k)
    (h : U ^ k * T.val ∈ B) (hc : Commute U T.val)
    (hu : IsNilpotent (U - 1)) (ht : Module.End.IsSemisimple (Matrix.toLin' T.val)) :
    U ∈ B := by
  have hn : IsNilpotent (U ^ k - 1) := by
    rw [← mul_geom_sum]
    refine Commute.isNilpotent_mul_right ?_ hu
    exact Commute.sum_right _ _ _ fun i _ =>
      ((Commute.refl U).sub_left (Commute.one_left U)).pow_right i
  have hc' : Commute (U ^ k - 1) T.val := (hc.pow_left k).sub_left (Commute.one_left _)
  have hs : T.val ∈ B := by
    refine semisimple_mem B (N := (U ^ k - 1) * T.val) ?_
      (hc'.mul_left (Commute.refl _)) (hc'.isNilpotent_mul_right hn) ht
    rwa [sub_mul, one_mul, sub_add_cancel]
  have hp : U ^ k - 1 ∈ B := by
    have hm := B.mul_mem h (inverse_mem B T hs)
    rw [mul_assoc, Units.mul_inv, mul_one] at hm
    exact B.sub_mem hm B.one_mem
  obtain ⟨d, hd⟩ := hu
  have hd' : (U - 1) ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  rw [← (unipotentMatrixPowerPolynomial K K κ d k hk U hd').2]
  exact B.sum_mem fun j _ => B.smul_mem (B.pow_mem hp j) _

variable {A : Type u} [Group A] (a : A →* A)

/-- Product along a segment of the forward orbit under the automorphism
of the semisimple part. -/
def normProduct : ℕ → A → A
  | 0, _ => 1
  | n + 1, y => y * normProduct n (a y)

theorem normProduct_twisted (z : A) (hz : a z = z) (k : ℕ) (x : A) :
    normProduct a k (x⁻¹ * z * a x) = x⁻¹ * z ^ k * a^[k] x := by
  induction k generalizing x with
  | zero => simp [normProduct]
  | succ k ih =>
    rw [normProduct, map_mul, map_mul, map_inv, hz, ih, Function.iterate_succ_apply,
      pow_succ']
    group

variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem continuous_normProduct (ha : Continuous a) (k : ℕ) :
    Continuous (normProduct a k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact continuous_id.mul (ih.comp ha)

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- Matrices whose conjugates as functions of a twisted orbit point
extend continuously to the ambient space. -/
def recoverable (ρ : A →* (Matrix κ κ K)ˣ) (y : A → A) :
    Subalgebra K (Matrix κ κ K) where
  carrier := {M | ∃ f : A → Matrix κ κ K, Continuous f ∧
    ∀ x, f (y x) = ((ρ x)⁻¹).val * M * (ρ x).val}
  mul_mem' := by
    rintro M N ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
    refine ⟨fun x => f x * g x, hf.mul hg, fun x => ?_⟩
    simp only [ef, eg, mul_assoc, Units.mul_inv_cancel_left]
  add_mem' := by
    rintro M N ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
    exact ⟨fun x => f x + g x, hf.add hg,
      fun x => by simp only [ef, eg, mul_add, add_mul]⟩
  algebraMap_mem' := by
    intro r
    refine ⟨fun _ => algebraMap K _ r, continuous_const, fun x => ?_⟩
    rw [mul_assoc, Algebra.commutes, ← mul_assoc, Units.inv_mul, one_mul]

theorem recoverable_unipotent [CharZero K] (ha : Continuous a)
    (ρ : A →* (Matrix κ κ K)ˣ) (hρ : Continuous ρ)
    {k : ℕ} (hk : 0 < k) (T : (Matrix κ κ K)ˣ)
    (ht : Module.End.IsSemisimple (Matrix.toLin' T.val))
    (he : ∀ x, ρ (a^[k] x) * T = T * ρ x)
    (z : A) (hz : a z = z) (hu : IsNilpotent ((ρ z).val - 1)) :
    (ρ z).val ∈ recoverable ρ (fun x => x⁻¹ * z * a x) := by
  apply unipotent_mem _ T hk _ _ hu ht
  · refine ⟨fun w => (ρ (normProduct a k w)).val * T.val,
      (Units.continuous_val.comp (hρ.comp (continuous_normProduct a ha k))).mul_const _, ?_⟩
    intro x
    have e : ρ (normProduct a k (x⁻¹ * z * a x)) * T =
        (ρ x)⁻¹ * ((ρ z) ^ k * T) * ρ x := by
      rw [normProduct_twisted a z hz, map_mul, map_mul, map_inv, map_pow, mul_assoc,
        he, mul_assoc, mul_assoc, mul_assoc]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val e
  · have e := he z
    rw [Function.iterate_fixed hz] at e
    exact congrArg Units.val e

omit [IsTopologicalGroup A] in
/-- A closed matrix embedding turns simultaneous continuous recovery of a
matrix and its inverse into control of the group element on compact sets. -/
theorem compact_recovery [T2Space K] (ρ : A →* (Matrix κ κ K)ˣ)
    (hρ : IsClosedEmbedding ρ) (y : A → A) (z : A)
    (h : (ρ z).val ∈ recoverable ρ y) :
    (∀ x, y x = y 1 → x⁻¹ * z * x = z) ∧
    ∀ S : Set A, IsCompact S → ∃ D : Set A, IsCompact D ∧
      ∀ x, y x ∈ S → x⁻¹ * z * x ∈ D := by
  have hi := inverse_mem (recoverable ρ y) (ρ z) h
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := hi
  constructor
  · intro x hx
    apply hρ.injective
    apply Units.ext
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, ← ef, hx, ef]
    simp
  · intro S hS
    let F : A → Matrix κ κ K × (Matrix κ κ K)ᵐᵒᵖ := fun w => (f w, MulOpposite.op (g w))
    have hF : Continuous F := hf.prodMk (MulOpposite.continuous_op.comp hg)
    exact ⟨_, (Units.isClosedEmbedding_embedProduct.comp hρ).isCompact_preimage
      (hS.image hF), fun x hx => ⟨y x, hx, by
        simp only [F, Function.comp_apply, Units.embedProduct_apply]
        simp only [map_mul, map_inv,
          mul_inv_rev, inv_inv, Units.val_mul, ef, eg, mul_assoc]⟩⟩

theorem twisted_control [CharZero K] [T2Space K]
    (σ : A ≃* A) (s z : A) (ha : Continuous a) (ea : ∀ x, a x = s * σ x * s⁻¹)
    (ρ : A →* (Matrix κ κ K)ˣ) (hρ : IsClosedEmbedding ρ)
    {k : ℕ} (hk : 0 < k) (T : (Matrix κ κ K)ˣ)
    (ht : Module.End.IsSemisimple (Matrix.toLin' T.val))
    (he : ∀ x, ρ (a^[k] x) * T = T * ρ x)
    (hz : a z = z) (hu : IsNilpotent ((ρ z).val - 1)) :
    (TwistedSpace.ofAut σ).centralizer (z * s) ≤ (TwistedSpace.ofAut σ).centralizer s ∧
    ∀ S : Set A, IsCompact S → ∃ C : Set A, IsCompact C ∧
      ∀ x, x⁻¹ * (z * s) * σ x ∈ S → x⁻¹ * s * σ x ∈ C := by
  obtain ⟨h, hc⟩ := compact_recovery ρ hρ _ z
    (recoverable_unipotent a ha ρ hρ.continuous hk T ht he z hz hu)
  have e (x : A) : x⁻¹ * z * a x = (x⁻¹ * (z * s) * σ x) * s⁻¹ := by
    rw [ea]
    group
  have es (x : A) : (x⁻¹ * z * x)⁻¹ * (x⁻¹ * (z * s) * σ x) = x⁻¹ * s * σ x := by
    group
  constructor
  · intro x hx
    change x⁻¹ * (z * s) * σ x = z * s at hx
    change x⁻¹ * s * σ x = s
    rw [← es, h x (by rw [e, hx, mul_inv_cancel_right, map_one, inv_one, one_mul, mul_one]), hx,
      inv_mul_cancel_left]
  · intro S hS
    obtain ⟨D, hD, hd⟩ := hc (S * {s⁻¹}) (hS.mul isCompact_singleton)
    refine ⟨D⁻¹ * S, hD.inv.mul hS, fun x hx => ?_⟩
    exact ⟨_, Set.inv_mem_inv.mpr (hd x (by rw [e]; exact ⟨_, hx, _, rfl, rfl⟩)),
      _, hx, es x⟩

end Recovery

section Rational

open Langlands.AlgebraicGeometry.PointTopology
open scoped MatrixGroups

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

theorem torus_matrix [CharZero F] (hG : IsTorus G) {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (t : rationalPoints G) :
    Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix t).val) := by
  let := hG.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom G.X.hom
  let f : CommAlgCat.of F F ⟶ CommAlgCat.of F (AlgebraicClosure F) :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType G
    hG.isMultiplicativeType ρ ((algSpec _).map f.op ≫ rationalPointEquiv F G.X t)
  rw [MatrixRepresentation.affineMatrix_naturality, ← JordanComponents.rationalMatrix_eq_affineMatrix] at h
  exact (BaseChange.isSemisimple_toLin'_map_iff (algebraMap F (AlgebraicClosure F))
    (ρ.rationalMatrix t).val).mp h

theorem adjointPower_apply (θ : G ≅ G) (s x : rationalPoints G) (k : ℕ) :
    (rationalPoints.map (adjointAt θ s).hom)^[k] x =
      x ≫ (adjointPower θ s k).hom.hom.hom := by
  induction k with
  | zero => exact (Category.comp_id x).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      show adjointPower θ s (k + 1) = adjointPower θ s k ≪≫ adjointAt θ s from
        Function.iterate_succ_apply' _ _ _, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc]
    rfl

theorem implementing_matrix [CharZero F] (hG : IsConnectedReductive G)
    {θ : G ≅ G} (hθ : FiniteGeometricOuterOrder θ) {s : rationalPoints G}
    (hs : TwistedSemisimple θ s) {n : ℕ} (ρ : MatrixRepresentation G (Fin n)) :
    let τ := (Matrix.GeneralLinearGroup.map (n := Fin n)
      (algebraMap F (AlgebraicClosure F))).comp ρ.rationalMatrix
    ∃ k : ℕ, 0 < k ∧ ∃ T : GL (Fin n) (AlgebraicClosure F),
      Module.End.IsSemisimple (Matrix.toLin' T.val) ∧
      ∀ x, τ ((rationalPoints.map (adjointAt θ s).hom)^[k] x) * T = T * τ x := by
  obtain ⟨k, hk, t, ht⟩ := adjointPower.exists_inner hθ s
  obtain ⟨B, D, i, j, hij, e, d, hi, hj⟩ := adjointPower.semisimple hs k
  let b := toAlgebraicClosure F
  let G' := (GroupScheme.baseChange b).obj G
  let σ := ρ.baseChange b
  have he : (GroupScheme.baseChange b).map (adjointAt (adjointPower θ s k) 1).hom =
      (G'.innerIso t).hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id, ← Functor.mapIso_hom, ht]
  rw [Functor.mapIso_hom, he] at hi hj
  obtain ⟨v, hv⟩ :=
    mem_torus_of_preserves_borelPair hG.baseChange_toAlgebraicClosure hij _ e d hi hj
  refine ⟨k, hk, σ.rationalMatrix t, ?_, ?_⟩
  · rw [hv]
    have h := torus_matrix hij.2.1.1 (σ.restrict j) v
    rw [MatrixRepresentation.rationalMatrix_restrict] at h
    exact h
  · let τ := (Matrix.GeneralLinearGroup.map (n := Fin n)
      (algebraMap F (AlgebraicClosure F))).comp ρ.rationalMatrix
    have eτ (x : rationalPoints G) :
        τ x = σ.rationalMatrix (baseChangeSectionHom b G x) := by
      apply Units.ext
      exact (ρ.rationalMatrix_baseChangeSectionHom
        (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))) x).symm
    intro x
    change τ _ * σ.rationalMatrix t = σ.rationalMatrix t * τ x
    rw [eτ, eτ, adjointPower_apply, baseChangeSectionHom_naturality, ← Functor.mapIso_hom,
      ht, comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv]
    group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

theorem rational_control (hG : IsConnectedReductive G) {θ : G ≅ G}
    (hθ : FiniteGeometricOuterOrder θ) {s z : rationalPoints G} (A : SemisimpleModel θ s)
    (hz : z ∈ neutralPoints A.i) (hu : IsUnipotentRational z) :
    (rationalTwist θ).centralizer (z * s) ≤ (rationalTwist θ).centralizer s ∧
    ∀ S : Set (rationalPoints G), IsCompact S → ∃ C : Set (rationalPoints G), IsCompact C ∧
      ∀ x, (rationalTwist θ).conj x (z * s) ∈ S → (rationalTwist θ).conj x s ∈ C := by
  let K := AlgebraicClosure F
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := LocalGalois.localNormedField_ultrametric F
  let := spectralNorm.nontriviallyNormedField F K
  let := spectralNorm.normedAlgebra F K
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{u} F G inferInstance inferInstance
  let τ := (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap F K)).comp ρ.rationalMatrix
  have hτ : IsClosedEmbedding τ :=
    (algebraMap_isometry (𝕜 := F) (𝕜' := K)).isClosedEmbedding.generalLinearGroup_map.comp
      (ρ.isClosedEmbedding_rationalMatrix hρ)
  obtain ⟨k, hk, T, ht, he⟩ := implementing_matrix hG hθ A.semisimple ρ
  have ea (x : rationalPoints G) : rationalPoints.map (adjointAt θ s).hom x =
      s * rationalPoints.mapEquiv θ x * s⁻¹ := by
    change x ≫ (θ ≪≫ G.innerIso s).hom.hom.hom = s * (x ≫ θ.hom.hom.hom) * s⁻¹
    rw [Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  apply twisted_control (rationalPoints.map (adjointAt θ s).hom) (rationalPoints.mapEquiv θ) s z
    (continuous_rationalPointMap F (adjointAt θ s).hom.hom.hom) ea τ hτ hk T ht he
  · have h : z⁻¹ * s * rationalPoints.mapEquiv θ z = s :=
      (schemeCentralizer G θ s A.Z A.i A.represents).2.1 hz
    rw [mul_assoc] at h
    rw [ea, inv_mul_eq_iff_eq_mul.mp h, mul_inv_cancel_right]
  · have h := (hu n ρ).map (algebraMap F K).mapMatrix
    rw [map_sub, map_one] at h
    exact h

end Rational

end OrbitalMass

open OrbitalMass Langlands.AlgebraicGeometry.PointTopology

/-- The covering direction of compact lifting only needs an open quotient map. -/
private theorem compact_lifts {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (L : Subgroup G)
    {D : Set (LeftQuotient L)} (hD : IsCompact D) :
    ∃ K : Set G, IsCompact K ∧ D ⊆ leftQuotientMap L '' K := by
  let q := leftQuotientMap L
  have hq : IsOpenQuotientMap q := leftQuotient_isOpenQuotientMap L
  choose r hr using hq.surjective
  choose C hC h using fun x => exists_compact_mem_nhds (r x)
  have hn (x : LeftQuotient L) : q '' C x ∈ 𝓝 x := by
    simpa only [hr x] using hq.isOpenMap.image_mem_nhds (h x)
  obtain ⟨I, _, hI⟩ := hD.elim_nhds_subcover (fun x => q '' C x) (fun x _ => hn x)
  refine ⟨⋃ x ∈ I, C x, I.isCompact_biUnion (fun x _ => hC x), ?_⟩
  simpa only [q, Set.image_iUnion] using hI

theorem equisingularJDescent : EquisingularJDescentStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG θ hθ s A z hz hu C dg _ m
  let H := (rationalTwist θ).centralizer s
  have hc := rational_control hG hθ A hz hu
  have hp := (schemeCentralizer G θ (z * s) C.Z C.i C.represents).2.1
  have hle : neutralPoints C.i ≤ H := hp.trans hc.1
  refine ⟨hle, hc.2, ?_⟩
  intro dh _
  let σ := rationalPoints.mapEquiv θ
  have hσ : Continuous σ := continuous_rationalPointMap F θ.hom.hom.hom
  have hH : IsClosed (H : Set (rationalPoints G)) := by
    change IsClosed {x : rationalPoints G | x⁻¹ * s * σ x = s}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul hσ) continuous_const
  refine mass_iff hle m dh hH σ hσ s z le_rfl hp ?_
  intro S hS
  obtain ⟨D, hD, hs⟩ := hc.2 S hS
  have hA := schemeCentralizer G θ s A.Z A.i A.represents
  have hproper := semisimpleOrbitProper G hG θ hθ s A hA.2.1
  obtain ⟨K, hK, eK⟩ := compact_lifts (neutralPoints A.i)
    (hproper.isCompact_preimage hD)
  refine ⟨K, hK, ?_⟩
  intro g hg
  have hx : leftQuotientMap (neutralPoints A.i) g ∈ leftQuotientMap (neutralPoints A.i) '' K := by
    exact eK (show leftQuotientMap (neutralPoints A.i) g ∈ _ from hs g hg)
  obtain ⟨k, hk, he⟩ := hx
  have hmem : g * k⁻¹ ∈ neutralPoints A.i := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  refine ⟨⟨g * k⁻¹, hA.2.1 hmem⟩, ?_⟩
  change (g * k⁻¹)⁻¹ * g ∈ K
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact hk

end Langlands.TraceFormula.Local

import Langlands.TraceFormula.Ordinary.RegularScalar
import Langlands.TraceFormula.Ordinary.RegularTwists

/-! # Simultaneous regularity of local normalizing factors on the twist axis -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical Topology ComplexConjugate RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideRatios ChamberSplitting

namespace ChamberSplitting

variable {E : Type} {P : Finset E} {q : Factors E}

/-- The two orientations in the positive coordinate agree locally up to
conjugation and a nonzero constant on the nonvanishing set. -/
structure PairedFactors (P : Finset E) (q : Factors E) : Prop where
  regular : ∀ α ∈ P, RegularScalar (q.pos α)
  opposite : ∀ α ∈ P, ∀ t, q.pos α t ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧
    ∀ᶠ v in 𝓝 t, q.neg α v = c * conj (q.pos α v)

namespace PairedFactors

theorem of_eq (hr : ∀ α ∈ P, RegularScalar (q.pos α))
    (he : ∀ α ∈ P, ∀ t, q.pos α t ≠ 0 → q.neg α t = conj (q.pos α t)) :
    PairedFactors P q := by
  refine ⟨hr, fun α hα t ht => ⟨1, one_ne_zero, ?_⟩⟩
  filter_upwards [(hr α hα).open_regular.mem_nhds ht] with v hv
  rw [one_mul, he α hα v hv]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a L : Submodule ℝ E}

/-- All the active positive factors have nonzero values. -/
def centers (a : Submodule ℝ E) (P : Finset E) (q : Factors E) : Set E :=
  {x | ∀ α ∈ P, q.pos α (coord a x α) ≠ 0}

theorem isOpen (hq : PairedFactors P q) : IsOpen (centers a P q) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => (eventually_all_finset P).mpr ?_
  intro α hα
  have hc : Continuous (fun y => coord a y α) := (innerSL ℝ (restrictedRoot a α : E)).continuous
  exact ((hq.regular α hα).open_regular.preimage hc).mem_nhds (hx α hα)

variable [MeasurableSpace E] [BorelSpace E]

theorem ae (hq : PairedFactors P q) (hP : P ∈ parabolics (subsystem R L) a) (hle : L ≤ a)
    (μ : Measure ↥(a ⊓ Lᗮ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x : ↥(a ⊓ Lᗮ) ∂μ, (x : E) ∈ centers a P q := by
  refine (eventually_all_finset P).mpr ?_
  intro α hα
  obtain ⟨hm, hn⟩ := chamber_root hP hα
  let φ := (innerSL ℝ (restrictedRoot a α : E)).comp (a ⊓ Lᗮ).subtypeL
  let v : ↥(a ⊓ Lᗮ) := ⟨restrictedRoot a α, (restrictedRoot a α).property, active_mem hle hm⟩
  have hv : φ v ≠ 0 := (real_inner_self_pos.mpr hn).ne'
  have hs : Function.Surjective φ.toLinearMap := by
    intro t
    exact ⟨(t / φ v) • v, show φ _ = t by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  exact (ae_comp_linearMap_mem_iff φ.toLinearMap μ volume hs
    (hq.regular α hα).open_regular.measurableSet).mpr (hq.regular α hα).ae

theorem phase {X : Type} [MeasurableSpace X] {p : X → ↥(a ⊓ Lᗮ)} {s : Set X}
    (hq : PairedFactors P q) (hp : Measurable p)
    (hs : ∀ x ∈ s, (p x : E) ∈ centers a P q) :
    PhaseFactors p s a P q (fun x => (p x : E)) := by
  apply PhaseFactors.of_conjugate
  intro α hα
  let φ := (innerSL ℝ (restrictedRoot a α : E)).comp (a ⊓ Lᗮ).subtypeL
  have hb : PolynomialBound p (fun x => φ (p x)) := by
    refine ⟨1, ‖φ‖, fun x => ?_⟩
    rw [pow_one]
    exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  refine ⟨q.pos α, (hq.regular α hα).phase (φ.continuous.measurable.comp hp) hb, fun x hx => ?_⟩
  obtain ⟨c, hc, he⟩ := hq.opposite α hα _ (hs x hx α hα)
  exact ⟨hs x hx α hα, 1, c, one_ne_zero, hc, he.mono fun _ hv => ⟨(one_mul _).symm, hv⟩⟩

end PairedFactors
end ChamberSplitting

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (N : S.Levi)

local notation "rootsAt" M:max => D.positive M ∩ subsystem D.R (D.a N)

/-- Rank-one local normalizations for the spherical global labels, in the
coordinates of the same root system as the outside products. -/
structure LocalNormalization where
  factors : ∀ M : S.Levi, M ≤ N → C.Spherical M → Factors D.E
  paired : ∀ M h σ, PairedFactors (rootsAt M) (factors M h σ)

namespace LocalNormalization

variable {D N} {M : S.Levi} {A : SectionFamily.{v,w} C N}
  (Z : LocalNormalization D N) (T : A.ParabolicFactorization D)

theorem positive (D : OutsideData C) (M N : S.Levi) :
    D.positive M ∩ subsystem D.R (D.a N) ∈ parabolics (subsystem D.R (D.a N)) (D.a M) := by
  obtain ⟨y, hy⟩ := exists_regular_point D.R (D.a N)
  rw [subsystem_eq D.roots hy]
  exact inter_leviRoots_mem_parabolics (D.parabolic M)

/-- Intersect a conull family domain with all the local regularity sets. -/
def domain : T.RegularDomain :=
  let U := T.regularDomain_nonempty.some
  { keep := fun M h σ => U.keep M h σ ∩ (fun η => (D.parameter h η : D.E)) ⁻¹'
      PairedFactors.centers (D.a M) (rootsAt M) (Z.factors M h σ)
    measurable := fun M h σ => (U.measurable M h σ).inter
      ((Z.paired M h σ).isOpen.measurableSet.preimage
        (measurable_subtype_coe.comp (D.parameter h).measurable))
    full := by
      intro M h σ
      have := D.haar h
      have hr := (Z.paired M h σ).ae (positive D M N) (D.antitone_a h)
        ((P.axis h).map (D.parameter h))
      exact (U.full M h σ).and (ae_of_ae_map (D.parameter h).measurable.aemeasurable hr)
    family := fun M h σ η hη => U.family M h σ η hη.1 }

theorem phase (h : M ≤ N) (σ : C.Spherical M) :
    PhaseFactors (D.parameter h) ((Z.domain T).keep M h σ) (D.a M) (rootsAt M)
      (Z.factors M h σ) (fun η => (D.parameter h η : D.E)) :=
  (Z.paired M h σ).phase (D.parameter h).measurable (fun _ hx => hx.2)

end LocalNormalization
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary

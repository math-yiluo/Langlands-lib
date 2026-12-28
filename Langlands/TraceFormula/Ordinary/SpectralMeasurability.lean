import Langlands.TraceFormula.Ordinary.DiscreteCountability
import Langlands.TraceFormula.Ordinary.SpectralCoefficient
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measurability of the spectral coefficient with multiplicities -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) {M N : S.Levi}

theorem OutsideData.measurable_weight (h : M ≤ N) (ρ : P.disc M) :
    Measurable (D.weight h ρ) := by
  have := C.countable_fibre ρ
  unfold OutsideData.weight
  exact Measurable.tsum fun σ =>
    measurable_const.mul ((D.estimate h σ.val).measurable.comp (D.parameter h).measurable)

namespace InducingFamilies

/-- Countable lists of possible inducing twists and measurable multiplicities.
The lists may repeat and may contain twists that do not contribute. -/
structure TwistLists (P : L.InducingFamilies.{0}) (N : S.Levi) where
  entry : ∀ M (h : M ≤ N), P.disc M → ℕ → L.Rep N → L.RelativeTwists h
  measurable : ∀ M h ρ n, Measurable (entry M h ρ n)
  cover : ∀ M h ρ π ξ, π ∈ P.constituents h ρ ξ → ∃ n, entry M h ρ n π = ξ
  multiplicity : ∀ M (h : M ≤ N) ρ, Measurable (fun x : L.Rep N × L.RelativeTwists h =>
    (P.constituents h ρ x.2).count x.1)

namespace TwistLists

variable (R : P.TwistLists N)

/-- The two natural indices specify a list position and a multiplicity index. -/
abbrev Index (P : L.InducingFamilies.{0}) (N : S.Levi) :=
  Σ M : Set.Iic N, ↥(P.disc M.val) × ℕ × ℕ

instance countableIndex : Countable (Index P N) := by
  have (M : S.Levi) := (P.countable M).to_subtype
  unfold Index
  infer_instance

def valid (x : Index P N) (π : L.Rep N) : Prop :=
  let e := R.entry x.1.val x.1.property x.2.1
  x.2.2.2 < (P.constituents x.1.property x.2.1 (e x.2.2.1 π)).count π ∧
    ∀ j < x.2.2.1, e j π ≠ e x.2.2.1 π

include D in
theorem measurableSet_valid (x : Index P N) : MeasurableSet {π | R.valid x π} := by
  rcases x with ⟨⟨M,h⟩,ρ,n,c⟩
  change M ≤ N at h
  let e := R.entry M h ρ
  have he (j) : Measurable (e j) := R.measurable M h ρ j
  have hs (j) : MeasurableSet {π | e j π ≠ e n π} := by
    have ht := measurableSet_eq_fun ((D.parameter h).measurable.comp (he j))
      ((D.parameter h).measurable.comp (he n))
    simp only [Function.comp_apply, (D.parameter h).injective.eq_iff] at ht
    exact ht.compl
  have hn : MeasurableSet {π | ∀ j < n, e j π ≠ e n π} := by
    rw [show {π | ∀ j < n, e j π ≠ e n π} =
        ⋂ j, ⋂ (_ : j < n), {π | e j π ≠ e n π} by ext; simp]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hs j
  exact (measurableSet_lt (show Measurable (fun _ : L.Rep N => c) from measurable_const)
    ((R.multiplicity M h ρ).comp (measurable_id.prodMk (he n)))).inter hn

def decode (π : L.Rep N) (x : {x // R.valid x π}) : P.Occurrence N π :=
  ⟨x.val.1.val, x.val.1.property, x.val.2.1,
    R.entry _ x.val.1.property x.val.2.1 x.val.2.2.1 π, ⟨x.val.2.2.2, x.property.1⟩⟩

private theorem first {α : Type*} (e : ℕ → α) (y : α) (hy : ∃ j, e j = y) :
    ∃ n, e n = y ∧ ∀ j < n, e j ≠ e n :=
  ⟨Nat.find hy, Nat.find_spec hy, fun _ hj h => Nat.find_min hy hj (h.trans (Nat.find_spec hy))⟩

theorem surjective (π : L.Rep N) : Function.Surjective (R.decode π) := by
  rintro ⟨M,h,ρ,ξ,⟨c,hc⟩⟩
  have he := R.cover M h ρ π ξ (Multiset.count_pos.mp (Nat.zero_le c |>.trans_lt hc))
  obtain ⟨n,rfl,hn⟩ := first (fun j => R.entry M h ρ j π) ξ he
  exact ⟨⟨⟨⟨M,h⟩,ρ,n,c⟩,hc,hn⟩, rfl⟩

theorem bijective (π : L.Rep N) : Function.Bijective (R.decode π) := by
  refine ⟨?_, R.surjective π⟩
  · rintro ⟨⟨⟨M,h⟩,ρ,n,c⟩,hn⟩ ⟨⟨⟨M',h'⟩,ρ',m,d⟩,hm⟩ he
    have hM : M = M' := congrArg Occurrence.source he
    subst M'
    have hρ : ρ = ρ' := by
      have heq := congrArg (fun y => (⟨y.source,y.rho⟩ : Σ K, ↥(P.disc K))) he
      have hr := (Sigma.mk.inj heq).2
      exact eq_of_heq hr
    subst ρ'
    have he' : R.entry M h ρ n π = R.entry M h ρ m π := by
      have heq := congrArg (fun y =>
        (⟨⟨y.source,y.le⟩,y.twist⟩ : Σ K : Set.Iic N, L.RelativeTwists K.property)) he
      have hr := (Sigma.mk.inj heq).2
      exact eq_of_heq hr
    have hnm : n = m := by
      rcases lt_trichotomy n m with hlt | heq | hgt
      · exact (hm.2 n hlt he').elim
      · exact heq
      · exact (hn.2 m hgt he'.symm).elim
    subst m
    have hcd : c = d := congrArg (fun y => y.copy.val) he
    subst d
    rfl

def equiv (π : L.Rep N) : {x // R.valid x π} ≃ P.Occurrence N π :=
  Equiv.ofBijective _ (R.bijective π)

include D R in
theorem measurableSet_spectrum : MeasurableSet (P.spectrum N) := by
  have he : P.spectrum N = ⋃ x, {π | R.valid x π} := by
    ext π
    rw [P.mem_spectrum_iff, Set.mem_iUnion]
    exact ⟨fun ⟨y⟩ => ⟨_, ((R.equiv π).symm y).property⟩,
      fun ⟨x,hx⟩ => ⟨R.decode π ⟨x,hx⟩⟩⟩
  rw [he]
  exact MeasurableSet.iUnion (R.measurableSet_valid D)

include D R in
theorem ae_mem : ∀ᵐ π ∂P.spectralMeasure N, π ∈ P.spectrum N :=
  P.ae_spectrum N (R.measurableSet_spectrum D)

def value (x : Index P N) : L.Rep N → ℂ :=
  {π | R.valid x π}.indicator fun π =>
    S.weight N x.1.val * D.weight x.1.property x.2.1 (R.entry _ x.1.property x.2.1 x.2.2.1 π)

theorem coefficient (π : L.Rep N) : spectralCoefficient D N π = ∑' x, R.value D x π := by
  rw [spectralCoefficient, ← (R.equiv π).tsum_eq]
  have hs : Function.support (fun x => R.value D x π) ⊆ {x | R.valid x π} := by
    intro x hx
    by_contra hn
    apply hx
    unfold value
    exact Set.indicator_of_notMem (show π ∉ {y | R.valid x y} from hn) _
  rw [← tsum_subtype_eq_of_support_subset hs]
  apply tsum_congr
  intro x
  unfold value
  rw [Set.indicator_of_mem (show π ∈ {y | R.valid x.val y} from x.property)]
  rfl

include R in
theorem measurable_coefficient : Measurable (spectralCoefficient D N) := by
  rw [show spectralCoefficient D N = fun π => ∑' x, R.value D x π from funext (R.coefficient D)]
  exact Measurable.tsum fun x => (measurable_const.mul
    ((D.measurable_weight x.1.property x.2.1).comp (R.measurable _ _ _ x.2.2.1))).indicator
      (R.measurableSet_valid D x)

include R in
theorem measurable_mul (f : L.Rep N → ℂ)
    (hf : Measurable (fun π : P.spectrum N => f π.val)) :
    StronglyMeasurable (fun π => spectralCoefficient D N π * f π) := by
  obtain ⟨g,hg,he⟩ := (MeasurableEmbedding.subtype_coe
    (R.measurableSet_spectrum D)).exists_measurable_extend hf (fun _ => ⟨0⟩)
  have heq : (fun π => spectralCoefficient D N π * f π) =
      fun π => spectralCoefficient D N π * g π := by
    funext π
    by_cases h : π ∈ P.spectrum N
    · exact congrArg (spectralCoefficient D N π * ·) (congrFun he ⟨π,h⟩).symm
    · have hz : spectralCoefficient D N π = 0 :=
        Classical.byContradiction fun hn => h (support_spectralCoefficient D N hn)
      simp only [hz, zero_mul]
  rw [heq]
  exact ((R.measurable_coefficient D).mul hg).stronglyMeasurable

end TwistLists
end InducingFamilies
end Langlands.TraceFormula.Ordinary.LeviInputs.Level

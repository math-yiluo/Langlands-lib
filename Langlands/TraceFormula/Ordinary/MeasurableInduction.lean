import Langlands.TraceFormula.Ordinary.InductionTransitions

/-! # Measurable multiplicity on general-position domains -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.AffineParameters

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M N : S.Levi}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  (A : D.AffineParameters N V) (U : P.Conull)

/-- On the retained parameters there is a single constituent in general
position, and the branch agrees there with a measurable function. -/
def RegularDomain : Prop :=
  A.GeneralOn U ∧ ∀ M (h : M ≤ N) (ρ : P.disc M),
    ∃ b : L.RelativeTwists h → L.Rep N, Measurable b ∧ Set.EqOn (P.branch h ρ) b (U.domain h ρ)

theorem exists_regularDomain {W : S.Levi → Type} [∀ N, NormedAddCommGroup (W N)]
    [∀ N, NormedSpace ℝ (W N)] [∀ N, MeasurableSpace (W N)]
    (X : ∀ N, D.AffineParameters N (W N)) :
    ∃ U : P.Conull, ∀ N, (X N).RegularDomain U := by
  have hex (M N : S.Levi) (h : M ≤ N) (ρ : P.disc M) :=
    exists_measurable_superset_of_null (ae_iff.mp (((X N).ae_general h ρ).and
      (P.measurable h ρ).ae_eq_mk))
  choose s hs hm hz using hex
  let Z : P.Conull := {
    domain := fun {M N} h ρ => (s M N h ρ)ᶜ
    measurable := fun h ρ => (hm _ _ h ρ).compl
    full := fun h ρ => by
      rw [ae_iff]
      simpa using hz _ _ h ρ }
  have good {M N : S.Levi} (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h)
      (hξ : ξ ∈ Z.domain h ρ) : (X N).General h ρ ξ ∧
        P.branch h ρ ξ = (P.measurable h ρ).mk _ ξ := by
    by_contra he
    exact hξ (hs M N h ρ he)
  exact ⟨Z, fun N => ⟨fun _ h ρ ξ hξ => (good h ρ ξ hξ).1,
    fun _ h ρ => ⟨_, (P.measurable h ρ).measurable_mk, fun ξ hξ => (good h ρ ξ hξ).2⟩⟩⟩

/-- Restrict the incidence condition while keeping the same affine maps. -/
def restrict : (U.outside D).AffineParameters N V where
  parameter := A.parameter
  measurable := A.measurable
  size := A.size
  chart := A.chart
  injective := A.injective
  occurs M h ρ ξ π hπ := A.occurs M h ρ ξ π ((U.mem_iff h ρ ξ π).mp hπ).2

namespace RegularDomain

variable {A U} [MeasurableEq (L.Rep N)]

theorem multiplicity (ha : A.RegularDomain U) (h : M ≤ N) (ρ : P.disc M) :
    Measurable (fun x : L.Rep N × L.RelativeTwists h =>
      (U.families.constituents h ρ x.2).count x.1) := by
  obtain ⟨b,hb,he⟩ := ha.2 M h ρ
  have hs : MeasurableSet {x : L.Rep N × L.RelativeTwists h | x.1 = b x.2} :=
    measurableSet_eq_fun measurable_fst (hb.comp measurable_snd)
  have hm : Measurable (fun x : L.Rep N × L.RelativeTwists h =>
      if x.1 = b x.2 then (1 : ℕ) else 0) := Measurable.ite hs measurable_const measurable_const
  convert hm.indicator ((U.measurable h ρ).preimage measurable_snd) using 1
  funext ⟨π,ξ⟩
  by_cases hξ : ξ ∈ U.domain h ρ
  · simp only [InducingFamilies.Conull.families, ite_eq_left hξ, (ha.1 M h ρ ξ hξ).1,
      he hξ, Multiset.count_singleton, Set.indicator, Set.mem_preimage]
  · simp [InducingFamilies.Conull.families, Set.indicator, hξ]

variable [FiniteDimensional ℝ V] [BorelSpace V]

/-- List all twists for the restricted transpose using only forward branch
measurability almost everywhere and measurable equality of target classes. -/
def lists (ha : A.RegularDomain U) : U.families.TwistLists N :=
  (A.restrict U).lists fun _ h ρ => ha.multiplicity h ρ

variable {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [MeasurableSpace V']
  [FiniteDimensional ℝ V'] [BorelSpace V'] {A' : D.AffineParameters N V'} {Z : P.Conull}

theorem ae_coefficient (ha : A.RegularDomain U) (hr : A.Radial)
    (hz : A'.RegularDomain Z) (hr' : A'.Radial) (hn : D.NormalizedAxes) :
    spectralCoefficient (U.outside D) N =ᵐ[P.spectralMeasure N]
      spectralCoefficient (Z.outside D) N := by
  have hs := measurableSet_eq_fun (ha.lists.measurable_coefficient (U.outside D))
    (hz.lists.measurable_coefficient (Z.outside D))
  change ∀ᵐ π ∂P.spectralMeasure N, spectralCoefficient (U.outside D) N π =
    spectralCoefficient (Z.outside D) N π
  rw [InducingFamilies.spectralMeasure, ← Measure.sum_fintype, Measure.ae_sum_iff]
  intro M
  unfold InducingFamilies.part
  split
  next h =>
    apply Measure.ae_smul_measure
    rw [InducingFamilies.induced, Measure.ae_sum_iff]
    intro ρ
    exact (ae_map_iff (P.measurable h ρ) hs).mpr (ae_coefficient_branch hn ha.1 hr hz.1 hr' h ρ)
  next => simp

end RegularDomain
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.AffineParameters

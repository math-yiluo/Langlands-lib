import Langlands.TraceFormula.Ordinary.AffineInduction

/-! # Independence of the general-position coefficient from the conull sets -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar normed inner finite measurable borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) {M K N : S.Levi}

/-- Change of relative twist parameter induced by an isometry of axes. -/
def transition (h : M ≤ N) (k : K ≤ N)
    (e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ)) :
    L.RelativeTwists h → L.RelativeTwists k :=
  (D.parameter k).symm ∘ e ∘ (D.parameter h)

theorem preserving_transition (hn : D.NormalizedAxes) (h : M ≤ N) (k : K ≤ N)
    (e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ)) :
    MeasurePreserving (D.transition h k e) (P.axis h) (P.axis k) :=
  (hn k).symm.comp (e.measurePreserving.comp (hn h))

namespace AffineParameters

variable {D} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  (A : D.AffineParameters N V) (hn : D.NormalizedAxes) {U : P.Conull} (Z : P.Conull)

include hn in
theorem ae_transition (h : M ≤ N) (ρ : P.disc M) :
    ∀ᵐ ξ ∂P.axis h, ∀ K (k : K ≤ N) (σ : P.disc K) i j
      (e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ)),
      (∀ x, A.chart M h ρ i x = A.chart K k σ j (e x)) →
        D.transition h k e ξ ∈ Z.domain k σ := by
  have (K : S.Levi) := (P.countable K).to_subtype
  refine ae_all_iff.mpr fun K => ae_all_iff.mpr fun k => ae_all_iff.mpr fun σ =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases he : ∃ e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ),
      ∀ x, A.chart M h ρ i x = A.chart K k σ j (e x)
  · obtain ⟨e,he⟩ := he
    have hm := D.preserving_transition hn h k e
    have hh : ∀ᵐ ξ ∂P.axis h, D.transition h k e ξ ∈ Z.domain k σ := by
      apply ae_of_ae_map hm.measurable.aemeasurable (p := fun η => η ∈ Z.domain k σ)
      rw [hm.map_eq]
      exact Z.full k σ
    filter_upwards [hh] with ξ hξ
    intro u hu
    have : u = e := LinearIsometryEquiv.ext fun x =>
      A.injective K k σ j ((hu x).symm.trans (he x))
    exact this.symm ▸ hξ
  exact ae_of_all _ fun _ e h => (he ⟨e,h⟩).elim

variable {A}

include hn in
theorem ae_retained (ha : A.GeneralOn U) (hr : A.Radial) (h : M ≤ N) (ρ : P.disc M) :
    ∀ᵐ ξ ∂P.axis h, ∀ x : P.Occurrence N (P.branch h ρ ξ),
      x.twist ∈ U.domain x.le x.rho → x.twist ∈ Z.domain x.le x.rho := by
  filter_upwards [U.full h ρ, P.regular h ρ, A.ae_transition hn Z h ρ] with ξ hξ hb ht
  intro x hx
  have hπ := (U.mem_iff h ρ ξ (P.branch h ρ ξ)).mpr ⟨hξ, by simp [hb]⟩
  have hπ' := (U.mem_iff x.le x.rho x.twist (P.branch h ρ ξ)).mpr
    ⟨hx, Multiset.count_pos.mp (Fin.pos x.copy)⟩
  obtain ⟨i,j,e,he,he'⟩ := matching ha hr hπ hπ'
  have hm := ht x.source x.le x.rho i j e he
  simpa only [transition, Function.comp_apply, he', MeasurableEquiv.symm_apply_apply] using hm

variable {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [MeasurableSpace V']
  {A' : D.AffineParameters N V'} {Z}

include hn in
theorem ae_coefficient_branch (ha : A.GeneralOn U) (hr : A.Radial)
    (ha' : A'.GeneralOn Z) (hr' : A'.Radial) (h : M ≤ N) (ρ : P.disc M) :
    ∀ᵐ ξ ∂P.axis h, spectralCoefficient (U.outside D) N (P.branch h ρ ξ) =
      spectralCoefficient (Z.outside D) N (P.branch h ρ ξ) := by
  filter_upwards [ae_retained hn Z ha hr h ρ, ae_retained hn U ha' hr' h ρ] with ξ hu hz
  have he : (fun x : P.Occurrence N (P.branch h ρ ξ) => x.twist ∈ U.domain x.le x.rho) =
      fun x => x.twist ∈ Z.domain x.le x.rho :=
    funext fun x => propext ⟨hu x, hz x⟩
  rw [U.coefficient D, Z.coefficient D, he]

include hn in
theorem ae_coefficient (ha : A.GeneralOn U) (hr : A.Radial)
    (ha' : A'.GeneralOn Z) (hr' : A'.Radial) (l : P.TwistLists N) :
    spectralCoefficient (U.outside D) N =ᵐ[P.spectralMeasure N]
      spectralCoefficient (Z.outside D) N := by
  have hs := measurableSet_eq_fun ((U.lists l).measurable_coefficient (U.outside D))
    ((Z.lists l).measurable_coefficient (Z.outside D))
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
    exact (ae_map_iff (P.measurable h ρ) hs).mpr (ae_coefficient_branch hn ha hr ha' hr' h ρ)
  next => simp

end AffineParameters
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

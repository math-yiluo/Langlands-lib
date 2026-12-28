import Langlands.TraceFormula.Ordinary.InductionTransitions

/-! # Weyl translates as distinct inducing occurrences almost everywhere -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}

namespace InducingFamilies

/-- The discrete inducing class together with the twist, before choosing
a constituent or a copy in the induction. -/
structure Point (P : L.InducingFamilies.{0}) (N : S.Levi) where
  source : S.Levi
  le : source ≤ N
  rho : P.disc source
  twist : L.RelativeTwists le

namespace Conull

variable (U : P.Conull) {π : L.Rep N}

def point (x : U.families.Occurrence N π) : P.Point N :=
  ⟨x.source, x.le, x.rho, x.twist⟩

theorem eq_of_point {x y : U.families.Occurrence N π} (he : U.point x = U.point y)
    (hs : P.constituents x.le x.rho x.twist = {π}) : x = y := by
  have hc : (U.families.constituents x.le x.rho x.twist).count π = 1 := by
    have hξ := U.twist_mem x
    change (if x.twist ∈ U.domain x.le x.rho then P.constituents x.le x.rho x.twist
      else 0).count π = 1
    rw [ite_eq_left hξ, hs, Multiset.count_singleton_self]
  rcases x with ⟨M,h,ρ,ξ,i⟩
  rcases y with ⟨K,k,σ,η,j⟩
  change (⟨M,h,ρ,ξ⟩ : P.Point N) = ⟨K,k,σ,η⟩ at he
  cases he
  change (U.families.constituents h ρ ξ).count π = 1 at hc
  have hij : i = j := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  cases hij
  rfl

end Conull
end InducingFamilies

namespace OutsideData

variable (D) (h : M ≤ N) (ρ : P.disc M)

/-- Data for a single conjugate inducing family. The linear map acts on
the whole axis. The three identities concern induction, the discrete
coefficient and the outside factor separately. -/
structure Conjugate where
  source : S.Levi
  le : source ≤ N
  rho : P.disc source
  axis : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a source ⊓ (D.a N)ᗮ)
  induced : ∀ᵐ ξ ∂P.axis h,
    P.constituents le rho (D.transition h le axis ξ) = P.constituents h ρ ξ
  fibre : C.Fibre ρ ≃ C.Fibre rho
  order : S.weylOrder source = S.weylOrder M
  discrete : ∀ σ, (C.component source).data.aDisc (fibre σ).val.val.val =
    (C.component M).data.aDisc σ.val.val.val
  outside : ∀ σ x, D.ratio source N (fibre σ).val (axis x) = D.ratio M N σ.val x

namespace Conjugate

variable {D h ρ} (R : D.Conjugate h ρ)

def point (ξ : L.RelativeTwists h) : P.Point N :=
  ⟨R.source, R.le, R.rho, D.transition h R.le R.axis ξ⟩

/-- Embed each translated axis back into the common Euclidean space. -/
def linear : ↥(D.a M ⊓ (D.a N)ᗮ) →ₗ[ℝ] D.E :=
  (D.a R.source ⊓ (D.a N)ᗮ).subtype.comp R.axis.toLinearEquiv.toLinearMap

theorem parameter_point (ξ : L.RelativeTwists h) :
    (D.parameter (R.point ξ).le (R.point ξ).twist).val = R.linear (D.parameter h ξ) := by
  exact congrArg Subtype.val ((D.parameter R.le).apply_symm_apply (R.axis (D.parameter h ξ)))

theorem ae_occurrence (hn : D.NormalizedAxes) (U : P.Conull) :
    ∀ᵐ ξ ∂P.axis h, ∃ x : U.families.Occurrence N (P.branch h ρ ξ),
      U.point x = R.point ξ ∧ Nonempty ((U.outside D).Transport h ρ ξ x) := by
  have hm := D.preserving_transition hn h R.le R.axis
  have ht : ∀ᵐ ξ ∂P.axis h, D.transition h R.le R.axis ξ ∈ U.domain R.le R.rho := by
    apply ae_of_ae_map hm.measurable.aemeasurable (p := fun η => η ∈ U.domain R.le R.rho)
    rw [hm.map_eq]
    exact U.full R.le R.rho
  filter_upwards [ht, R.induced, P.regular h ρ] with ξ hξ hi hb
  have hp := (U.mem_iff R.le R.rho _ (P.branch h ρ ξ)).mpr
    ⟨hξ, by rw [hi, hb]; exact Multiset.mem_singleton_self _⟩
  refine ⟨⟨R.source, R.le, R.rho, D.transition h R.le R.axis ξ,
    ⟨0, Multiset.count_pos.mpr hp⟩⟩, rfl, ⟨⟨R.fibre, R.order, R.discrete, ?_⟩⟩⟩
  intro σ
  change D.ratio R.source N (R.fibre σ).val
    (D.parameter R.le (D.transition h R.le R.axis ξ)) = D.ratio M N σ.val (D.parameter h ξ)
  simp only [transition, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  exact R.outside _ _

end Conjugate

/-- A choice of conjugates indexed by Weyl cosets with distinct linear
maps on the relative axis. -/
structure WeylInduction where
  move : LeviSystem.WeylCosets h → D.Conjugate h ρ
  faithful : Function.Injective fun w => (move w).linear

namespace WeylInduction

variable {D h ρ} (W : D.WeylInduction h ρ)

theorem ae_injective :
    ∀ᵐ ξ ∂P.axis h, Function.Injective fun w => (W.move w).point ξ := by
  have := D.haar h
  have hi : ∀ᵐ x ∂(P.axis h).map (D.parameter h), ∀ w v,
      (W.move w).linear x = (W.move v).linear x → w = v := by
    refine ae_all_iff.mpr fun w => ae_all_iff.mpr fun v => ?_
    by_cases he : w = v
    · exact ae_of_all _ fun _ _ => he
    let f := (W.move w).linear - (W.move v).linear
    have hf : LinearMap.ker f ≠ ⊤ := by
      intro hh
      apply he
      apply W.faithful
      exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hh)
    rw [ae_iff]
    refine measure_mono_null ?_ (Measure.addHaar_submodule _ _ hf)
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (Classical.byContradiction
      fun hn => hx (fun eq => (hn eq).elim)))
  filter_upwards [ae_of_ae_map (D.parameter h).measurable.aemeasurable hi] with ξ hξ
  intro w v he
  apply hξ w v
  rw [← (W.move w).parameter_point, ← (W.move v).parameter_point]
  exact congrArg (fun p : P.Point N => (D.parameter p.le p.twist).val) he

theorem ae_embedding (hn : D.NormalizedAxes) (U : P.Conull) :
    ∀ᵐ ξ ∂P.axis h,
      ∃ i : LeviSystem.WeylCosets h ↪ U.families.Occurrence N (P.branch h ρ ξ),
        ∀ w, U.point (i w) = (W.move w).point ξ ∧
          Nonempty ((U.outside D).Transport h ρ ξ (i w)) := by
  filter_upwards [W.ae_injective, ae_all_iff.mpr fun w =>
    (W.move w).ae_occurrence hn U] with ξ hi hx
  choose i he ht using hx
  have hinj : Function.Injective i := fun w v hw =>
    hi ((he w).symm.trans ((congrArg U.point hw).trans (he v)))
  exact ⟨⟨i,hinj⟩, fun w => ⟨he w,ht w⟩⟩

end WeylInduction
end OutsideData
end Langlands.TraceFormula.Ordinary.LeviInputs.Level

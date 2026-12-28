import Langlands.TraceFormula.Ordinary.WeylInduction

/-! # Exhaustion of the retained transpose by Weyl translates -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.WeylInduction

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M N : S.Levi}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {h : M ≤ N} {ρ : P.disc M} (W : D.WeylInduction h ρ) (A : D.AffineParameters N V)

/-- Compare only whole families related by a fixed linear isometry
identifying two parameter charts. Either the inducing data are conjugate
along this isometry or the induced multisets differ almost everywhere. -/
def Separation : Prop :=
  ∀ K (k : K ≤ N) (σ : P.disc K) i j
    (e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ)),
    (∀ x, A.chart M h ρ i x = A.chart K k σ j (e x)) →
      (∃ w, ∀ ξ, (W.move w).point ξ = ⟨K,k,σ,D.transition h k e ξ⟩) ∨
      ∀ᵐ ξ ∂P.axis h, P.constituents h ρ ξ ≠ P.constituents k σ (D.transition h k e ξ)

variable {W A} {U : P.Conull}

theorem ae_separation (hs : W.Separation A) :
    ∀ᵐ ξ ∂P.axis h, ∀ K (k : K ≤ N) (σ : P.disc K) i j
      (e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ)),
      (∀ x, A.chart M h ρ i x = A.chart K k σ j (e x)) →
      P.constituents h ρ ξ = P.constituents k σ (D.transition h k e ξ) →
      ∃ w, (W.move w).point ξ = ⟨K,k,σ,D.transition h k e ξ⟩ := by
  have (K : S.Levi) := (P.countable K).to_subtype
  refine ae_all_iff.mpr fun K => ae_all_iff.mpr fun k => ae_all_iff.mpr fun σ =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases he : ∃ e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ),
      ∀ x, A.chart M h ρ i x = A.chart K k σ j (e x)
  · obtain ⟨e,he⟩ := he
    have hh : ∀ᵐ ξ ∂P.axis h,
        P.constituents h ρ ξ = P.constituents k σ (D.transition h k e ξ) →
        ∃ w, (W.move w).point ξ = ⟨K,k,σ,D.transition h k e ξ⟩ := by
      rcases hs K k σ i j e he with ⟨w,hw⟩ | hu
      · exact ae_of_all _ fun ξ _ => ⟨w, hw ξ⟩
      exact hu.mono fun _ hu hx => (hu hx).elim
    filter_upwards [hh] with ξ hξ
    intro u hu
    have : u = e := LinearIsometryEquiv.ext fun x =>
      A.injective K k σ j ((hu x).symm.trans (he x))
    subst u
    exact hξ
  exact ae_of_all _ fun _ e hu => (he ⟨e,hu⟩).elim

theorem singleton (ha : A.GeneralOn U) {π : L.Rep N}
    (x : U.families.Occurrence N π) :
    P.constituents x.le x.rho x.twist = {π} := by
  have hx := (ha x.source x.le x.rho x.twist (U.twist_mem x)).1
  have hm := ((U.mem_iff x.le x.rho x.twist π).mp (Multiset.count_pos.mp (Fin.pos x.copy))).2
  have he := Multiset.mem_singleton.mp (hx ▸ hm : π ∈ {P.branch x.le x.rho x.twist})
  exact hx.trans (congrArg (fun z => ({z} : Multiset (L.Rep N))) he.symm)

theorem ae_exhaust (ha : A.GeneralOn U) (hr : A.Radial) (hs : W.Separation A) :
    ∀ᵐ ξ ∂P.axis h, ∀ x : U.families.Occurrence N (P.branch h ρ ξ),
      ∃ w, (W.move w).point ξ = U.point x := by
  filter_upwards [ae_separation hs, P.regular h ρ, U.full h ρ] with ξ ht hb hξ
  intro x
  have hπ := (U.mem_iff h ρ ξ (P.branch h ρ ξ)).mpr ⟨hξ, by simp [hb]⟩
  have hm : P.branch h ρ ξ ∈ U.families.constituents x.le x.rho x.twist :=
    Multiset.count_pos.mp (Fin.pos x.copy)
  obtain ⟨i,j,e,he,hp⟩ := AffineParameters.matching ha hr hπ hm
  have htw : D.transition h x.le e ξ = x.twist :=
    (congrArg (D.parameter x.le).symm hp).trans ((D.parameter x.le).symm_apply_apply _)
  have heq : P.constituents h ρ ξ = P.constituents x.le x.rho (D.transition h x.le e ξ) := by
    rw [htw]
    exact hb.trans (singleton ha x).symm
  obtain ⟨w,hw⟩ := ht x.source x.le x.rho i j e he heq
  exact ⟨w, hw.trans (congrArg (fun η => (⟨x.source,x.le,x.rho,η⟩ : P.Point N)) htw)⟩

theorem ae_regular (hn : D.NormalizedAxes) (ha : A.GeneralOn U) (hr : A.Radial)
    (hs : W.Separation A) :
    ∀ᵐ ξ ∂P.axis h, (U.outside D).Regular h ρ ξ (P.branch h ρ ξ) := by
  filter_upwards [W.ae_embedding hn U, ae_exhaust ha hr hs] with ξ hi hx
  obtain ⟨i,hi⟩ := hi
  have surj : Function.Surjective i := by
    intro x
    obtain ⟨w,hw⟩ := hx x
    exact ⟨w, (U.eq_of_point (hw.symm.trans (hi w).1.symm) (singleton ha x)).symm⟩
  exact ⟨Equiv.ofBijective i ⟨i.injective,surj⟩, fun w => (hi w).2⟩

theorem ae_weight (hn : D.NormalizedAxes) (ha : A.GeneralOn U) (hr : A.Radial)
    (hs : W.Separation A) :
    ∀ᵐ ξ ∂P.axis h, spectralCoefficient (U.outside D) N (P.branch h ρ ξ) = D.weight h ρ ξ :=
  (ae_regular hn ha hr hs).mono fun _ hξ => (U.outside D).coefficient_regular hξ

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData.WeylInduction

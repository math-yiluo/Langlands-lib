import Langlands.TraceFormula.Ordinary.SectionRealization

/-! # Pointwise regular normalized chambers with the same global operators -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3600000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.ParabolicFactorization

open OutsideSplitting ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M N : S.Levi}
  {A : SectionFamily.{v,w} C N} {H : D.HeightPairing}
  (T : A.ParabolicFactorization D)

/-- Measurable conull sets on which every matrix coefficient is a family. -/
structure RegularDomain where
  keep : ∀ M (h : M ≤ N) (_ : C.Spherical M), Set (L.RelativeTwists h)
  measurable : ∀ M h σ, MeasurableSet (keep M h σ)
  full : ∀ M h σ, ∀ᵐ η ∂P.axis h, η ∈ keep M h σ
  family : ∀ M h σ, ∀ η ∈ keep M h σ, ∀ z y,
    IsFamily (subsystem D.R (D.a N)) (D.a M) ((T.normalized M h σ η).matrix z y)

theorem regularDomain_nonempty : Nonempty T.RegularDomain := by
  have hex (M : S.Levi) (h : M ≤ N) (σ : C.Spherical M) :=
    exists_measurable_superset_of_null (ae_iff.mp
      ((T.regular M h σ).mono (fun _ hr => hr.2.1)))
  choose s hs hm hz using hex
  refine ⟨⟨fun M h σ => (s M h σ)ᶜ, fun M h σ => (hm M h σ).compl, ?_, ?_⟩⟩
  · intro M h σ
    rw [ae_iff]
    simpa using hz M h σ
  · intro M h σ η hη
    by_contra hn
    exact hη (hs M h σ hn)

namespace RegularDomain

variable {T} (U : T.RegularDomain)

/-- Cut only the normalized chambers. The global operators stay unchanged
even on the omitted twists. -/
def restrict : A.ParabolicFactorization D where
  globalOp := T.globalOp
  normalized M h σ η := if η ∈ U.keep M h σ then T.normalized M h σ η else 0
  regular M h σ := by
    filter_upwards [T.regular M h σ, U.full M h σ] with η hr hη
    simpa only [ite_eq_left hη] using hr

theorem normalized_eq (h : M ≤ N) (σ : C.Spherical M)
    {η : L.RelativeTwists h} (hη : η ∈ U.keep M h σ) :
    U.restrict.normalized M h σ η = T.normalized M h σ η :=
  ite_eq_left hη

theorem family_all (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h) (z y) :
    IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((U.restrict.normalized M h σ η).matrix z y) := by
  by_cases he : η ∈ U.keep M h σ
  · rw [U.normalized_eq h σ he]
    exact U.family M h σ η he z y
  · simp only [restrict, ite_eq_right he]
    unfold Operators.matrix
    simp only [Pi.zero_apply, zero_apply, inner_zero_right]
    exact ⟨fun _ _ => contDiff_const, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem localRealization {J : D.LocalSpectrum.{w,r} H} (R : T.LocalRealization J) :
    U.restrict.LocalRealization J := by
  refine ⟨R.closed, ?_, R.constituents, ?_⟩
  · intro M h σ
    filter_upwards [R.intertwiners M h σ] with η hr Q hQ
    obtain ⟨I⟩ := hr Q hQ
    let := I.add
    let := I.module
    exact ⟨⟨I.V, I.target, I.J, I.injective, I.intertwines, I.ratio⟩⟩
  · intro M K i k σ
    have := D.axis_sFinite J.axes k.le
    have hr := U.full M (i.trans k.le) σ
    rw [← (D.measurePreserving_join J.axes i k.le).map_eq] at hr
    have hreg := Measure.ae_ae_of_ae_prod
      (ae_of_ae_map (D.join i k.le).measurable.aemeasurable hr)
    filter_upwards [hreg, R.stages M K i k σ] with ξ rξ hξ
    filter_upwards [rξ, hξ] with ψ rψ hψ
    unfold ChamberFactorization.InStages at hψ ⊢
    simp only [chambers, U.normalized_eq (i.trans k.le) σ rψ]
    exact hψ

end RegularDomain
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.ParabolicFactorization

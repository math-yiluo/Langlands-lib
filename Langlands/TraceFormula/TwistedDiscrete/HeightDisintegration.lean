import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod

/-! # Haar disintegration over a centrally split height map -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace Langlands.TraceFormula.TwistedDiscrete

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- A continuous height homomorphism with a continuous central section. -/
structure HeightSplit (G A : Type*) [Group G] [TopologicalSpace G]
    [Group A] [TopologicalSpace A] where
  h : G →ₜ* A
  z : A →ₜ* G
  section_h : ∀ x, h (z x) = x
  central : ∀ x g, Commute (z x) g

namespace HeightSplit

variable (S : HeightSplit G A)

private def kernelPart (g : G) : S.h.toMonoidHom.ker :=
  ⟨g * (S.z (S.h g))⁻¹, by
    change S.h (g * (S.z (S.h g))⁻¹) = 1
    rw [map_mul, map_inv, S.section_h, mul_inv_cancel]⟩

/-- Coordinates on the group in the kernel and the height group. -/
def coordinates : S.h.toMonoidHom.ker × A ≃ₜ* G where
  toFun p := p.1.val * S.z p.2
  invFun g := (S.kernelPart g, S.h g)
  left_inv p := by
    have hp : S.h p.1.val = 1 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      change p.1.val * S.z p.2 * (S.z (S.h (p.1.val * S.z p.2)))⁻¹ = p.1.val
      rw [map_mul, hp, one_mul, S.section_h, mul_inv_cancel_right]
    · change S.h (p.1.val * S.z p.2) = p.2
      rw [map_mul, hp, one_mul, S.section_h]
  right_inv g := inv_mul_cancel_right g (S.z (S.h g))
  map_mul' p q := by
    change (p.1.val * q.1.val) * S.z (p.2 * q.2) =
      (p.1.val * S.z p.2) * (q.1.val * S.z q.2)
    rw [map_mul]
    exact (S.central p.2 q.1.val).symm.mul_mul_mul_comm _ _
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
    (S.z.continuous.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk _ S.h.continuous
    exact (continuous_id.mul (S.z.continuous.comp S.h.continuous).inv).subtype_mk _

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace A] [BorelSpace A] [T2Space A]
  [SecondCountableTopology A] [LocallyCompactSpace A]

/-- Fix Haar measures on the ambient group and the heights. On the fibre
`h (a * g) = 1` there is a measure whose product with height Haar reconstructs
ambient Haar by `(g,x) ↦ g * z x`. -/
theorem exists_fibre (μ : Measure G) [μ.IsHaarMeasure] (m : Measure A) [m.IsHaarMeasure]
    (a : G) : ∃ ν : Measure G, SFinite ν ∧ (∀ᵐ g ∂ν, S.h (a * g) = 1) ∧
      MeasurePreserving (fun p : G × A => p.1 * S.z p.2) (ν.prod m) μ := by
  let K := S.h.toMonoidHom.ker
  have hclosed : IsClosed (K : Set G) := isClosed_singleton.preimage S.h.continuous
  let : LocallyCompactSpace K := hclosed.locallyCompactSpace
  let dk : Measure K := Measure.haar
  let raw := (dk.prod m).map S.coordinates
  have : raw.IsHaarMeasure := S.coordinates.isHaarMeasure_map (dk.prod m)
  let r := Measure.haarScalarFactor μ raw
  let dk' := r • dk
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have : SigmaFinite dk' := by
    unfold dk' dk
    infer_instance
  have hcoord : Measurable S.coordinates := S.coordinates.continuous.measurable
  have he : MeasurePreserving S.coordinates (dk'.prod m) μ := by
    refine ⟨S.coordinates.continuous.measurable, ?_⟩
    rw [show dk' = r • dk from rfl, Measure.prod_smul_left,
      Measure.map_smul _ hcoord.aemeasurable]
    exact (Measure.isMulLeftInvariant_eq_smul μ raw).symm
  let j : K → G := fun k => a⁻¹ * k.val
  have hj : Measurable j := (continuous_const.mul continuous_subtype_val).measurable
  refine ⟨dk'.map j, inferInstance, ?_, ?_⟩
  · apply (ae_map_iff hj.aemeasurable (p := fun g => S.h (a * g) = 1) (measurableSet_eq_fun
      (S.h.continuous.measurable.comp (measurable_const.mul measurable_id)) measurable_const)).2
    exact Filter.Eventually.of_forall fun k => by
      rw [show a * j k = k.val from mul_inv_cancel_left _ _]
      exact k.property
  · have hp : MeasurePreserving j dk' (dk'.map j) := ⟨hj, rfl⟩
    have hprod := hp.prod (MeasurePreserving.id m)
    have hmul : Measurable (fun p : G × A => p.1 * S.z p.2) :=
      measurable_fst.mul (S.z.continuous.measurable.comp measurable_snd)
    refine ⟨hmul, ?_⟩
    rw [← hprod.map_eq, Measure.map_map hmul hprod.measurable]
    have hfun : (fun p : G × A => p.1 * S.z p.2) ∘ Prod.map j id =
        (fun g => a⁻¹ * g) ∘ S.coordinates := by
      funext p
      exact mul_assoc _ _ _
    rw [hfun]
    exact ((measurePreserving_mul_left μ a⁻¹).comp he).map_eq

end HeightSplit
end Langlands.TraceFormula.TwistedDiscrete

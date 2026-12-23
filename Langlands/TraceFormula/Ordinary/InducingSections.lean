import Langlands.TraceFormula.Ordinary.OutsideFixed

/-! # Central and compact translation in the section model of induction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete

universe v w

variable {M H : Type} [Group M] [Group H] [TopologicalSpace M] [TopologicalSpace H]

/-- A strongly continuous unitary action with a dense realization by sections.
The Levi covariance below is only imposed on the norm-one subgroup, where
both the height twist and the half modulus are trivial. -/
structure InducingSections (i : M →* H) (π : UnitaryClass.{0,w} M) where
  E : Type v
  [normed : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  ρ : Representation ℂ H E
  norm : ∀ g v, ‖ρ g v‖ = ‖v‖
  continuous : ∀ v, Continuous (fun g => ρ g v)
  sections : Submodule ℂ E
  dense : Dense (sections : Set E)
  stable : ∀ g (v : sections), ρ g v.val ∈ sections
  eval : sections →ₗ[ℂ] (H → π.model.P.space)
  injective : Function.Injective eval
  translate : ∀ g (v : sections) x, eval ⟨ρ g v.val, stable g v⟩ x = eval v (x * g)
  covariance : ∀ m v x, eval v (i m * x) = π.model.act m (eval v x)

attribute [instance] InducingSections.normed InducingSections.innerSpace InducingSections.complete

namespace InducingSections

variable {i : M →* H} {π : UnitaryClass.{0,w} M} (R : InducingSections.{v,w} i π)

def isometry (g : H) : R.E →ₗᵢ[ℂ] R.E :=
  { R.ρ g with norm_map' := R.norm g }

/-- The scalar action of a common central element extends by density. -/
theorem central (z : H) (hz : z ∈ Subgroup.center H) (m : M) (hi : i m = z)
    (c : ℂ) (hc : ∀ w, π.model.act m w = c • w) (v : R.E) : R.ρ z v = c • v := by
  have he : Set.EqOn (R.ρ z) (fun y => c • y) (R.sections : Set R.E) := by
    intro y hy
    let w : R.sections := ⟨y, hy⟩
    have hw : (⟨R.ρ z w.val, R.stable z w⟩ : R.sections) = c • w := by
      apply R.injective
      funext x
      rw [R.translate, Subgroup.mem_center_iff.mp hz x, ← hi, R.covariance, hc, map_smul]
      rfl
    exact congrArg (fun a : R.sections => a.val) hw
  exact he.closure (R.isometry z).continuous (continuous_const.smul continuous_id) (R.dense v)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (dg : Measure H) [IsFiniteMeasureOnCompacts dg]

omit [SecondCountableTopology H] in
private theorem integrable (f : C_c(H, ℂ)) (v : R.E) :
    Integrable (fun x => f x • R.ρ x v) dg :=
  (f.continuous.smul (R.continuous v)).integrable_of_hasCompactSupport
    f.hasCompactSupport.smul_right

/-- The integrated representation, linear in the compactly supported test. -/
def action : C_c(H, ℂ) →ₗ[ℂ] (R.E →L[ℂ] R.E) where
  toFun f := integratedOperator dg R.norm (fun v => (R.continuous v).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  map_add' f g := by
    ext v : 1
    simp only [add_apply, integratedOperator_apply,
      CompactlySupportedContinuousMap.add_apply, add_smul]
    exact integral_add (R.integrable dg f v) (R.integrable dg g v)
  map_smul' c f := by
    ext v : 1
    simp only [smul_apply, integratedOperator_apply,
      CompactlySupportedContinuousMap.smul_apply, RingHom.id_apply, smul_assoc, integral_smul]

theorem action_apply (f : C_c(H, ℂ)) (v : R.E) :
    R.action dg f v = ∫ g, f g • R.ρ g v ∂dg := by
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, integratedOperator_apply]

variable [IsTopologicalGroup H] {Z : Subgroup H}

/-- Left translation of the test cancels the corresponding group action. -/
theorem act_translate [Measure.IsMulLeftInvariant dg] (z : Z) (f : C_c(H, ℂ)) (v : R.E) :
    R.ρ z.val (R.action dg (CentralLift.translate z f) v) = R.action dg f v := by
  change R.isometry z.val _ = _
  rw [action_apply, action_apply, ← (R.isometry z.val).integral_comp_comm,
    ← integral_mul_left_eq_self (μ := dg) (fun g => f g • R.ρ g v) z.val]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change R.isometry z.val (f (z.val * x) • R.ρ x v) = f (z.val * x) • R.ρ (z.val * x) v
  rw [map_smul, map_mul R.ρ]
  rfl

theorem action_translate [Measure.IsMulLeftInvariant dg] (z : Z) (hz : z.val ∈ Subgroup.center H)
    (m : M) (hi : i m = z.val) (c : Circle) (hc : ∀ w, π.model.act m w = (c : ℂ) • w)
    (f : C_c(H, ℂ)) :
    R.action dg (CentralLift.translate z f) = (c : ℂ)⁻¹ • R.action dg f := by
  ext v : 1
  rw [smul_apply, ← R.act_translate dg z f v, R.central _ hz m hi _ hc,
    inv_smul_smul₀ (Circle.coe_ne_zero _)]

variable (dz : Measure Z) [Measure.IsMulRightInvariant dz]
  (ζ : Z →* Circle) [MeasurableSpace (LeftQuotient Z)] {dq : Measure (LeftQuotient Z)}

theorem action_eq (hZ : Z ≤ Subgroup.center H) (hχ : ∀ z : Z, ∀ v, R.ρ z.val v = (ζ z : ℂ) • v)
    (hq : IsCompatible Z dg dz dq) {f g : C_c(H, ℂ)}
    (he : CentralLift.project dz ζ f = CentralLift.project dz ζ g) :
    R.action dg f = R.action dg g := by
  ext v : 1
  rw [action_apply, action_apply]
  apply ext_inner_left ℂ
  intro u
  let w : (⊤ : Submodule ℂ R.E) := ⟨v, trivial⟩
  have h := fun a => (CentralLift.inner_integrated dz ζ dg R.continuous ⊤ hZ
    (fun z y _ => hχ z y) hq a w u).2
  exact (h f).trans (by rw [he]; exact (h g).symm)

theorem fixed [Measure.IsMulLeftInvariant dg] (hZ : Z ≤ Subgroup.center H)
    (hχ : ∀ z : Z, ∀ v, R.ρ z.val v = (ζ z : ℂ) • v)
    (hq : IsCompatible Z dg dz dq) (f : C_c(H, ℂ)) (k : H)
    (he : ∀ x, CentralLift.project dz ζ f (k * x) = CentralLift.project dz ζ f x)
    (v : R.E) : R.ρ k (R.action dg f v) = R.action dg f v := by
  let b : (⊤ : Subgroup H) := ⟨k, trivial⟩
  have hp : CentralLift.project dz ζ (CentralLift.translate b f) = CentralLift.project dz ζ f := by
    funext x
    rw [← he x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change f (k * (z.val * x)) * _ = f (z.val * (k * x)) * _
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (hZ z.property) k, mul_assoc]
  have ht := R.act_translate dg b f v
  rw [R.action_eq dg dz ζ hZ hχ hq hp] at ht
  exact ht

end InducingSections

end Langlands.TraceFormula.Ordinary

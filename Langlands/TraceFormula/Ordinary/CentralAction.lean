import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Extension of the norm-one action by a central character -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.CentralDatum

open CentralFibre

private theorem descend_hom {X Y M : Type*} [Group X] [Group Y] [Monoid M] (p : X →* Y)
    (hp : Function.Surjective p) (a : X →* M) (ha : ∀ x, p x = 1 → a x = 1) :
    ∃ b : Y →* M, ∀ x, b (p x) = a x := by
  choose s hs using hp
  have he (x : X) : a (s (p x)) = a x := by
    have h := ha (s (p x) * x⁻¹) (by rw [map_mul, hs, map_inv, mul_inv_cancel])
    simpa only [← map_mul, inv_mul_cancel_right, one_mul] using congrArg (· * a x) h
  refine ⟨{ toFun := fun y => a (s y)
            map_one' := ha _ (hs 1)
            map_mul' := ?_ }, he⟩
  intro y z
  simpa only [map_mul, hs] using he (s y * s z)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] (A : CentralDatum F G)

/-- Multiplication from the centre times the norm-one group to the height domain. -/
def combine : A.Z × normOneSubgroup F G →ₜ* domain A.Z where
  toFun p := ofCentral A.Z p.1 * ofNormOne A.Z p.2
  map_one' := Subtype.ext (one_mul _)
  map_mul' p q := by
    apply Subtype.ext
    change p.1.val * q.1.val * (p.2.val * q.2.val) = (p.1.val * p.2.val) * (q.1.val * q.2.val)
    rw [mul_assoc, ← mul_assoc q.1.val, ← Subgroup.mem_center_iff.mp (A.central q.1.property),
      mul_assoc, mul_assoc]
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : A.Z × normOneSubgroup F G => p.1.val * p.2.val)
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

theorem combine_surjective : Function.Surjective A.combine := by
  intro y
  obtain ⟨z,hz⟩ := (mem_domain A.Z y.val).mp y.property
  exact ⟨(z⁻¹, ⟨_,hz⟩), Subtype.ext (inv_mul_cancel_left z.val y.val)⟩

theorem combine_quotient [LocallyOfFiniteType G.X.hom]
    (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G))) :
    IsOpenQuotientMap A.combine := by
  have : LocallyCompactSpace A.Z := A.closed.locallyCompactSpace
  have : SecondCountableTopology A.Z :=
    TopologicalSpace.Subtype.secondCountableTopology (A.Z : Set (AdelicGroupPoints F G))
  have : LocallyCompactSpace (domain A.Z) := hd.locallyCompactSpace
  exact ⟨A.combine_surjective, A.combine.continuous,
    A.combine.toMonoidHom.isOpenMap_of_sigmaCompact A.combine_surjective A.combine.continuous⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (ρ : Representation ℂ (normOneSubgroup F G) E)
  (hz : ∀ z : kernel A.Z, ∀ v, ρ z.val v = (A.onKernel z : ℂ) • v)

private def productAction : Representation ℂ (A.Z × normOneSubgroup F G) E where
  toFun p := (A.ζ p.1 : ℂ) • ρ p.2
  map_one' := by
    change (A.ζ 1 : ℂ) • ρ 1 = 1
    rw [map_one, map_one, Circle.coe_one, one_smul]
  map_mul' p q := by
    ext v
    change (A.ζ (p.1 * q.1) : ℂ) • ρ (p.2 * q.2) v =
      (A.ζ p.1 : ℂ) • ρ p.2 ((A.ζ q.1 : ℂ) • ρ q.2 v)
    rw [map_mul, map_mul, Circle.coe_mul, Module.End.mul_apply, map_smul, smul_smul]

include hz in
private theorem productAction_kernel (p : A.Z × normOneSubgroup F G) (hp : A.combine p = 1) :
    A.productAction ρ p = 1 := by
  have he : p.2.val = p.1.val⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hp)
  let z : kernel A.Z := ⟨p.2, show p.2.val ∈ A.Z from he ▸ A.Z.inv_mem p.1.property⟩
  have hi : inclusion A.Z z = p.1⁻¹ := Subtype.ext he
  ext v
  change (A.ζ p.1 : ℂ) • ρ z.val v = v
  rw [hz, onKernel, MonoidHom.comp_apply, hi, smul_smul, ← Circle.coe_mul,
    ← map_mul, mul_inv_cancel, map_one, Circle.coe_one, one_smul]

include hz in
private theorem extension_exists :
    ∃ R : Representation ℂ (domain A.Z) E, ∀ p, R (A.combine p) = A.productAction ρ p :=
  descend_hom A.combine.toMonoidHom A.combine_surjective (A.productAction ρ)
    (A.productAction_kernel ρ hz)

/-- The action on the global height domain with prescribed central character. -/
def extendAction : Representation ℂ (domain A.Z) E := (A.extension_exists ρ hz).choose

theorem extendAction_combine (p : A.Z × normOneSubgroup F G) (v : E) :
    A.extendAction ρ hz (A.combine p) v = (A.ζ p.1 : ℂ) • ρ p.2 v := by
  rw [extendAction, (A.extension_exists ρ hz).choose_spec p]
  rfl

theorem extendAction_normOne (x : normOneSubgroup F G) (v : E) :
    A.extendAction ρ hz (ofNormOne A.Z x) v = ρ x v := by
  have he := A.extendAction_combine ρ hz (1,x) v
  rw [show A.combine (1,x) = ofNormOne A.Z x from one_mul _] at he
  simpa only [map_one, Circle.coe_one, one_smul] using he

theorem extendAction_central (z : A.Z) (v : E) :
    A.extendAction ρ hz (ofCentral A.Z z) v = (A.ζ z : ℂ) • v := by
  have he := A.extendAction_combine ρ hz (z,1) v
  rw [show A.combine (z,1) = ofCentral A.Z z from mul_one _] at he
  simpa only [map_one, Module.End.one_apply] using he

theorem continuous_extendAction [LocallyOfFiniteType G.X.hom]
    (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G)))
    (hc : ∀ v, Continuous (fun g => ρ g v)) (v : E) :
    Continuous (fun y => A.extendAction ρ hz y v) := by
  apply (A.combine_quotient hd).continuous_comp_iff.mp
  simp only [Function.comp_def, A.extendAction_combine]
  exact (continuous_subtype_val.comp (A.continuous.comp continuous_fst)).smul
    ((hc v).comp continuous_snd)

theorem norm_extendAction (hu : ∀ g v, ‖ρ g v‖ = ‖v‖) (y : domain A.Z) (v : E) :
    ‖A.extendAction ρ hz y v‖ = ‖v‖ := by
  obtain ⟨p,rfl⟩ := A.combine_surjective y
  rw [A.extendAction_combine, norm_smul, Circle.norm_coe, one_mul, hu]

end Langlands.TraceFormula.Ordinary.CentralDatum

import Langlands.Stabilization.TwistedElliptic.RelativeCentre
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof
import Langlands.Topology.ComplexCharacterExtension

/-! # Detecting the central intersection by integral characters -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.RelativeCentre

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
open Endoscopy.LocalDuality Multiplicative Representation

universe u

set_option autoImplicit false
set_option maxHeartbeats 700000

private theorem finite_annihilator {T : Type*} [CommGroup T] [Finite T]
    (H : Subgroup (T →* ℂˣ)) (χ : T →* ℂˣ)
    (h : ∀ t : T, (∀ ψ ∈ H, ψ t = 1) → χ t = 1) : χ ∈ H := by
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom T ℂ
  have hm : χ ∈ (e (e.symm (OrderDual.toDual H))).ofDual := by
    apply (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ _ _).mpr
    intro t ht
    exact h t ((CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ H t).mp ht)
  rw [OrderIso.apply_symm_apply] at hm
  exact hm

/-- A subgroup of fixed characters containing the identity component
is detected by evaluation on the character module. -/
theorem detect {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module.Finite ℤ M]
    (ρ : Representation ℤ Γ M) (H : Subgroup (fixedDual ρ))
    (hH : Subgroup.connectedComponentOfOne (fixedDual ρ) ≤ H) (χ : fixedDual ρ)
    (h : ∀ m : M, (∀ ψ ∈ H, ψ.val (ofAdd m) = 1) → χ.val (ofAdd m) = 1) :
    χ ∈ H := by
  obtain ⟨hf, _, e, he⟩ := componentDuality ρ
  have hm : torsionRestriction ρ χ ∈ H.map (torsionRestriction ρ) := by
    apply finite_annihilator
    intro t ht
    obtain ⟨m, hm⟩ := Coinvariants.mk_surjective ρ t.toAdd.val
    have hval (ψ : fixedDual ρ) : torsionRestriction ρ ψ t = ψ.val (ofAdd m) := by
      change onCoinvariants ρ ψ (ofAdd t.toAdd.val) = _
      rw [← hm]
      rfl
    rw [hval]
    apply h m
    intro ψ hψ
    rw [← hval]
    exact ht _ ⟨ψ, hψ, rfl⟩
  obtain ⟨ψ, hψ, hp⟩ := hm
  have heq : component ρ (χ / ψ) = 1 := by
    rw [map_div, div_eq_one]
    apply e.injective
    rw [he, he, hp]
  have hd := hH ((QuotientGroup.eq_one_iff (χ / ψ)).mp heq)
  simpa only [div_mul_cancel] using H.mul_mem hd hψ

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  (A : GlobalData F D)

private def realize : Kappa A.pull →* center L.toMatrixLGroup :=
  A.G.eval.symm.toMonoidHom.comp (Kappa A.pull).subtype

private theorem eval_realize (χ : Kappa A.pull) : A.G.eval (realize A χ) = χ.val :=
  A.G.eval.apply_symm_apply _

private theorem continuous_realize : Continuous (realize A) := by
  apply A.G.inducing.continuous_iff.mpr
  refine continuous_pi fun m => ?_
  change Continuous fun χ => A.G.eval (realize A χ) (ofAdd m)
  simp only [eval_realize]
  exact (continuous_apply m).comp
    (show Continuous (coordinates (twistPowers A.pull)) from continuous_induced_dom)

private theorem commute_twist (χ : Kappa A.pull) :
    D.s * (realize A χ).val = (realize A χ).val * D.s := by
  obtain ⟨y, hy, he⟩ := twist_eval A (realize A χ)
  have ey : y = realize A χ := by
    apply A.G.eval.injective
    apply MonoidHom.ext
    intro x
    have ht := χ.property (ofAdd (1 : ℤ)) x.toAdd
    rw [twistPowers_one] at ht
    change A.G.eval y (ofAdd x.toAdd) = _
    rw [he x.toAdd, eval_realize]
    exact ht
  exact mul_inv_eq_iff_eq_mul.mp (hy.symm.trans (congrArg Subtype.val ey))

private def intersection : Subgroup (Kappa A.pull) :=
  D.dual.comap ((center L.toMatrixLGroup).subtype.comp (realize A))

private theorem neutral_le :
    Subgroup.connectedComponentOfOne (Kappa A.pull) ≤ intersection A := by
  intro χ hχ
  let f := (center L.toMatrixLGroup).subtype.comp (realize A)
  have hc : Continuous f := continuous_subtype_val.comp (continuous_realize A)
  have h1 : (1 : ComplexGL L.n) ∈ f '' connectedComponent (1 : Kappa A.pull) :=
    ⟨1, mem_connectedComponent, map_one f⟩
  change f χ ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group}
  rw [D.dual_eq]
  refine (isPreconnected_connectedComponent.image f hc.continuousOn).subset_connectedComponentIn
    h1 ?_ ⟨χ, hχ, rfl⟩
  rintro _ ⟨ψ, _, rfl⟩
  exact ⟨(realize A ψ).property.1, commute_twist A ψ⟩

private theorem fixed_of_invariant (z : center L.toMatrixLGroup)
    (h : ∀ m, A.G.eval z (ofAdd (A.pull m)) = A.G.eval z (ofAdd m)) :
    A.G.eval z ∈ Kappa A.pull := by
  intro n x
  change A.G.eval z (ofAdd ((A.pull ^ n.toAdd) x)) = A.G.eval z (ofAdd x)
  refine zpow_induction_left (g := A.pull)
    (P := fun a => A.G.eval z (ofAdd (a x)) = A.G.eval z (ofAdd x))
    rfl (fun a ha => (h (a x)).trans ha) (fun a ha => ?_) n.toAdd
  have hi := h (A.pull.symm (a x))
  rw [A.pull.apply_symm_apply] at hi
  exact hi.symm.trans ha

/-- The annihilator of the relative character module is exactly the central
intersection with the endoscopic dual. -/
theorem annihilator (z : center L.toMatrixLGroup) :
    z.val ∈ D.dual ↔ ∀ m ∈ characters A, A.G.eval z (ofAdd m) = 1 := by
  refine ⟨fun hz m hm => (mem_characters A m).mp hm z hz, fun h => ?_⟩
  have hinv (m : A.G.M) : A.G.eval z (ofAdd (A.pull m)) = A.G.eval z (ofAdd m) := by
    have hd := h _ (difference_mem A m)
    rw [ofAdd_sub, map_div, div_eq_one] at hd
    exact hd
  let χ : Kappa A.pull := ⟨A.G.eval z, fixed_of_invariant A z hinv⟩
  have hz : realize A χ = z := A.G.eval.symm_apply_apply _
  rw [← hz]
  apply detect (twistPowers A.pull) (intersection A) (neutral_le A) χ
  intro m hm
  apply h m
  apply (mem_characters A m).mpr
  intro y hy
  have he (x : A.G.M) : A.G.eval y (ofAdd (A.pull x)) = A.G.eval y (ofAdd x) := by
    obtain ⟨t, ht, hs⟩ := twist_eval A y
    have ey : t = y := Subtype.ext (by rw [ht, D.commute_s_of_mem_dual hy, mul_inv_cancel_right])
    rw [← hs, ey]
  let ψ : Kappa A.pull := ⟨A.G.eval y, fixed_of_invariant A y he⟩
  apply hm ψ
  change (realize A ψ).val ∈ D.dual
  rwa [show realize A ψ = y from A.G.eval.symm_apply_apply _]

/-- Restrict an ambient central character to the relative module. -/
def restrict : center L.toMatrixLGroup →* (Multiplicative (relative A).toSubmodule →* ℂˣ) :=
  (MonoidHom.compHom' (P := ℂˣ)
    (relative A).toSubmodule.subtype.toAddMonoidHom.toMultiplicative).comp A.G.eval.toMonoidHom

theorem restrict_surjective : Function.Surjective (restrict A) := by
  intro χ
  let j := (relative A).toSubmodule.subtype.toAddMonoidHom.toMultiplicative
  have hj : Function.Injective j := by
    intro x y h
    exact toAdd.injective (Subtype.ext (congrArg toAdd h))
  obtain ⟨ψ, hψ⟩ := Langlands.Topology.exists_complex_character_extension j hj χ
  obtain ⟨z, rfl⟩ := A.G.eval.surjective ψ
  exact ⟨z, hψ⟩

theorem restrict_eq (y z : center L.toMatrixLGroup) :
    restrict A y = restrict A z ↔ y.val * z.val⁻¹ ∈ D.dual := by
  rw [← div_eq_one, ← map_div (restrict A) y z]
  change restrict A (y / z) = 1 ↔ (y / z).val ∈ D.dual
  rw [annihilator A]
  exact ⟨fun h m hm => DFunLike.congr_fun h (ofAdd ⟨m, hm⟩),
    fun h => MonoidHom.ext fun x => h x.toAdd.val x.toAdd.property⟩

variable (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)

include hL hT in
theorem lift_iff (z : center L.toMatrixLGroup) :
    z.val ∈ centralLifts D ↔ restrict A z ∈ fixedDual (relative A).toRepresentation := by
  rw [(automorphismIndices A hL hT).1 z.val z.property]
  constructor
  · intro h σ m
    obtain ⟨b, hb, hσ⟩ := lift_action A σ
    obtain ⟨y, hy, he⟩ := A.G.action b (D.le hb) z
    have hr : restrict A y = restrict A z := (restrict_eq A y z).mpr (hy.symm ▸ h b hb)
    rw [← hr]
    change A.G.eval y (ofAdd (A.G.ρ σ m.val)) = A.G.eval y (ofAdd m.val)
    rw [← hσ, he]
    exact DFunLike.congr_fun hr.symm (ofAdd m)
  · intro h b hb
    obtain ⟨y, hy, he⟩ := A.G.action b (D.le hb) z
    rw [← hy, ← restrict_eq A]
    apply MonoidHom.ext
    intro m
    let σ := A.projection b.2
    let n := (relative A).toRepresentation σ⁻¹ m.toAdd
    have hn : (relative A).toRepresentation σ n = m.toAdd := by
      unfold n
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    change restrict A y (ofAdd m.toAdd) = restrict A z (ofAdd m.toAdd)
    rw [← hn, h σ n]
    exact he n.val

/-- Central lifts evaluated as Galois-fixed characters on the relative module. -/
def onLifts (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual) :
    centralLifts D →* fixedDual (relative A).toRepresentation :=
  ((restrict A).comp (Subgroup.inclusion (show centralLifts D ≤ center L.toMatrixLGroup from
    inf_le_left))).codRestrict _ fun z =>
      (lift_iff A hL hT ⟨z.val, z.property.1⟩).mp z.property

theorem onLifts_surjective : Function.Surjective (onLifts A hL hT) := by
  intro χ
  obtain ⟨z, hz⟩ := restrict_surjective A χ.val
  have hm := (lift_iff A hL hT z).mpr (hz.symm ▸ χ.property)
  exact ⟨⟨z.val, hm⟩, Subtype.ext hz⟩

theorem onLifts_ker : (onLifts A hL hT).ker = (centralMap D).ker := by
  ext x
  let z : center L.toMatrixLGroup := ⟨x.val, x.property.1⟩
  have hr : restrict A z = 1 ↔ x.val ∈ D.dual := by
    simpa only [map_one, Subgroup.coe_one, inv_one, mul_one] using restrict_eq A z 1
  have hc : centralMap D x = 1 ↔ x.val ∈ D.dual :=
    QuotientGroup.eq_one_iff (⟨x.val, x.property.2⟩ : D.aut)
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hc, ← hr]
  exact Subtype.ext_iff

/-- The central quotient as the fixed complex characters of the relative
module, as an abstract group. -/
def quotientEquiv : centralQuotient D ≃* fixedDual (relative A).toRepresentation :=
  (QuotientGroup.quotientMulEquivOfEq (onLifts_ker A hL hT).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (onLifts_surjective A hL hT))

theorem quotientEquiv_mk (z : centralLifts D) :
    quotientEquiv A hL hT (QuotientGroup.mk z) = onLifts A hL hT z := rfl

end Langlands.Stabilization.TwistedElliptic.RelativeCentre

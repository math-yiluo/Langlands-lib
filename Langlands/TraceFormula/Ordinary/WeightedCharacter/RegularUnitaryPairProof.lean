import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularUnitaryPair

/-! # Cancellation and extension of both unitary operators -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open UnramifiedOperatorFamily
universe u v w

namespace RegularUnitaryPair

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]

attribute [local instance] pairTopology

set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (fun a => (rationalNormCharacters M a).toMul)
local notation "uz" => unitaryToUnramified M

set_option maxHeartbeats 800000 in
private theorem remove (hM : IsConnectedReductive M) (D : Set Xu) (hD : Dense D)
    (A : D → V ≃ₗᵢ[ℂ] W)
    (hp : OperatorQuotient (fun z : D => uz z.val)
      (fun b => Nonempty (RationalUnitaryPoleFactorization M b))
      (fun z => (A z).toLinearIsometry.toLinearMap)) :
    ∃ B : Xu → V →ₗᵢ[ℂ] W,
      (∀ z : D, ∀ v, B z.val v = A z v) ∧
      OperatorQuotient uz (fun _ => True) (fun z => (B z).toLinearMap) ∧
      ∀ v, Continuous fun z => B z v := by
  obtain ⟨b, N, ⟨⟨rs, d, rfl, hd⟩⟩, hN, hb, he⟩ := hp
  let r := rationalUnitaryPoleProduct M rs
  have hbound : HasClearedUnitaryBound M N (r * d) := by
    refine hasClearedUnitaryBound_of_dense M N hN (r * d) D hD fun v =>
      ⟨‖v‖, norm_nonneg _, ?_⟩
    intro z hz
    rw [he ⟨z,hz⟩, LinearMap.smul_apply, norm_smul, mul_comm ‖v‖]
    exact le_of_eq (congrArg (_ * ·) ((A ⟨z,hz⟩).norm_map v))
  obtain ⟨Q, hQ, hfac, _⟩ :=
    exists_polynomial_operator_quotient_of_unitary_pole_list M hM rs N hN d hbound
  let T := fun z : Xu => (d.val (uz z))⁻¹ • Q (uz z)
  have hagree : ∀ z : D, ∀ v, T z.val v = A z v := by
    intro z v
    have h₁ := he z
    rw [hfac] at h₁
    change r.val (uz z.val) • Q (uz z.val) =
      (r.val (uz z.val) * d.val (uz z.val)) • (A z).toLinearIsometry.toLinearMap at h₁
    rw [mul_smul] at h₁
    have hr : r.val (uz z.val) ≠ 0 := left_ne_zero_of_mul (hb z)
    apply_fun ((r.val (uz z.val))⁻¹ • ·) at h₁
    rw [inv_smul_smul₀ hr, inv_smul_smul₀ hr] at h₁
    dsimp only [T]
    rw [h₁, inv_smul_smul₀ (hd z.val)]
    rfl
  have hu : Continuous uz := continuous_subtype_val.subtype_mk fun z => z.property.1
  have hcont : ∀ v, Continuous fun z => T z v := by
    intro v
    exact (((continuous_unramifiedRegularFunction _ d).comp hu).inv₀ hd).smul
      ((continuous_of_polynomial_univ (fun z => Q z v) (hQ v)).comp hu)
  have hnorm : ∀ z v, ‖T z v‖ = ‖v‖ := by
    intro z v
    refine congrFun (Continuous.ext_on hD (hcont v).norm (continuous_const (y := ‖v‖)) ?_) z
    intro y hy
    exact (congrArg norm (hagree ⟨y,hy⟩ v)).trans ((A ⟨y,hy⟩).norm_map v)
  refine ⟨fun z => ⟨T z, hnorm z⟩, hagree, ⟨d, Q, trivial, hQ, hd, ?_⟩, hcont⟩
  intro z
  exact (smul_inv_smul₀ (hd z) (Q (uz z))).symm

private theorem inverse_on_closure {Y : Type*} [TopologicalSpace Y] {D : Set Y} (hD : Dense D)
    (B : Y → V →ₗᵢ[ℂ] W) (C : Y → W →ₗᵢ[ℂ] V)
    (hB : ∀ v, Continuous fun z => B z v) (hC : ∀ w, Continuous fun z => C z w)
    (h : ∀ z : D, ∀ v, C z.val (B z.val v) = v) (z : Y) (v : V) : C z (B z v) = v := by
  have hc : Continuous fun y => C y (B y v) := by
    refine continuous_iff_continuousAt.mpr fun x => ((hC (B x v)).tendsto x).congr_dist ?_
    simpa only [LinearIsometry.dist_map, dist_comm] using
      (tendsto_iff_dist_tendsto_zero.mp ((hB v).tendsto x))
  exact congrFun (Continuous.ext_on hD hc (continuous_const (y := v))
    (fun y hy => h ⟨y,hy⟩ v)) z

end RegularUnitaryPair

open RegularUnitaryPair

theorem regularUnitaryPair : RegularUnitaryPairStatement.{u,v,w} := by
  intro F _ _ _ _ M _ _ hM V _ _ W _ _ D hD A hA hA'
  obtain ⟨B, he, hp, hc⟩ := remove M hM D hD A hA
  obtain ⟨C, he', hp', hc'⟩ := remove M hM D hD (fun z => (A z).symm) hA'
  have hr := inverse_on_closure hD C B hc' hc (fun z w => by simp only [he, he',
    LinearIsometryEquiv.apply_symm_apply])
  let U := fun z => LinearIsometryEquiv.ofSurjective (B z) (fun w => ⟨C z w, hr z w⟩)
  have hinv : ∀ z, (U z).symm.toLinearIsometry.toLinearMap = (C z).toLinearMap := by
    intro z
    ext w
    exact ((U z).symm_apply_eq.mpr (hr z w).symm)
  have heq : ∀ z : D, U z.val = A z := fun z => LinearIsometryEquiv.ext (he z)
  refine ⟨U, ⟨heq, hp, ?_, hc, ?_⟩, ?_⟩
  · simp only [hinv]
    exact hp'
  · intro w
    change Continuous fun z => (U z).symm.toLinearIsometry.toLinearMap w
    simp only [hinv]
    exact hc' w
  · intro T hT
    funext z
    apply LinearIsometryEquiv.ext
    intro v
    refine congrFun (Continuous.ext_on hD (hT.2.2.2.1 v) (hc v) ?_) z
    intro y hy
    exact (DFunLike.congr_fun (hT.1 ⟨y,hy⟩) v).trans (he ⟨y,hy⟩ v).symm

end Langlands.TraceFormula.Ordinary.WeightedCharacter

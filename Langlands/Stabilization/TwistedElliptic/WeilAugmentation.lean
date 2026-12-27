import Langlands.Stabilization.TwistedElliptic.WeilTransfer

/-! # Dimension shifting the invariant tensors for Weil transfer -/

noncomputable section

open CategoryTheory groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass.Augmentation

open Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (A D : Rep.{u} R G)

def total : (G → D) →ₗ[R] D where
  toFun x := ∑ g, x g
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

private def permute (s : G) : (total D).ker →ₗ[R] (total D).ker where
  toFun x := ⟨fun g => D.ρ s (x.val (s⁻¹ * g)), by
    change ∑ g, D.ρ s (x.val (s⁻¹ * g)) = 0
    have hs : (∑ g, x.val (s⁻¹ * g)) = ∑ g, x.val g :=
      Equiv.sum_comp (Equiv.mulLeft s⁻¹) x.val
    rw [← map_sum, hs, show ∑ g, x.val g = 0 from x.property, map_zero]⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun _ => map_smul _ _ _)

/-- The kernel of summation with the diagonal action. -/
abbrev kernel : Rep.{u} R G := Rep.of (X := (total D).ker)
  { toFun := permute D
    map_one' := by
      refine LinearMap.ext fun x => Subtype.ext (funext fun g => ?_)
      change D.ρ 1 (x.val (1⁻¹ * g)) = x.val g
      rw [inv_one, one_mul, map_one]
      rfl
    map_mul' := by
      intro s t
      refine LinearMap.ext fun x => Subtype.ext (funext fun g => ?_)
      change D.ρ (s*t) (x.val ((s*t)⁻¹ * g)) = D.ρ s (D.ρ t (x.val (t⁻¹ * (s⁻¹ * g))))
      rw [mul_inv_rev, mul_assoc, Rep.ρ_mul, LinearMap.comp_apply] }

def coord (g : G) : kernel D →ₗ[R] D :=
  (LinearMap.proj g).comp (total D).ker.subtype

theorem coord_action (s g : G) (x : kernel D) :
    coord D g ((kernel D).ρ s x) = D.ρ s (coord D (s⁻¹*g) x) := rfl

theorem coord_sum (x : kernel D) : ∑ g, coord D g x = 0 := x.property

open Classical in
/-- Difference between a cocharacter supported at `g` and at the identity. -/
def diff (g : G) : D →ₗ[R] kernel D :=
  ((LinearMap.single R (fun _ : G => D) g) - LinearMap.single R (fun _ : G => D) 1).codRestrict
    (total D).ker (by
      intro x
      change ∑ i, ((Pi.single g x : G → D) i - (Pi.single 1 x : G → D) i) = 0
      simp [Finset.sum_sub_distrib, Pi.single_apply])

open Classical in
theorem coord_diff (s g : G) (x : D) :
    coord D s (diff D g x) = (if s = g then x else 0) - (if s = 1 then x else 0) := by
  change (Pi.single g x : G → D) s - (Pi.single 1 x : G → D) s = _
  simp [Pi.single_apply]

theorem diff_action (s g : G) (x : D) :
    (kernel D).ρ s (diff D g x) = diff D (s*g) (D.ρ s x) - diff D s (D.ρ s x) := by
  classical
  refine Subtype.ext (funext fun t => ?_)
  change coord D t ((kernel D).ρ s (diff D g x)) =
    coord D t (diff D (s*g) (D.ρ s x) - diff D s (D.ρ s x))
  rw [coord_action, map_sub, coord_diff, coord_diff, coord_diff, inv_mul_eq_iff_eq_mul,
    inv_mul_eq_iff_eq_mul, mul_one]
  simp only [map_sub, apply_ite (D.ρ s), map_zero]
  abel

def coordTensor (g : G) : (A ⊗[R] kernel D) →ₗ[R] (A ⊗[R] D) :=
  TensorProduct.map LinearMap.id (coord D g)

def diffTensor (g : G) : (A ⊗[R] D) →ₗ[R] (A ⊗[R] kernel D) :=
  TensorProduct.map LinearMap.id (diff D g)

theorem coordTensor_action (s g : G) (x : A ⊗[R] kernel D) :
    coordTensor A D g ((A ⊗ kernel D).ρ s x) =
      (A ⊗ D).ρ s (coordTensor A D (s⁻¹*g) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    change A.ρ s a ⊗ₜ[R] coord D g ((kernel D).ρ s x) = _
    rfl

theorem coordTensor_sum (x : A ⊗[R] kernel D) : ∑ g, coordTensor A D g x = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, zero_add]
  | tmul a x =>
    change ∑ g, a ⊗ₜ[R] coord D g x = 0
    rw [← TensorProduct.tmul_sum, coord_sum, TensorProduct.tmul_zero]

theorem diffTensor_action (s g : G) (x : A ⊗[R] D) :
    (A ⊗ kernel D).ρ s (diffTensor A D g x) =
      diffTensor A D (s*g) ((A ⊗ D).ρ s x) - diffTensor A D s ((A ⊗ D).ρ s x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | tmul a x =>
    change A.ρ s a ⊗ₜ[R] (kernel D).ρ s (diff D g x) =
      A.ρ s a ⊗ₜ[R] diff D (s*g) (D.ρ s x) - A.ρ s a ⊗ₜ[R] diff D s (D.ρ s x)
    rw [diff_action, TensorProduct.tmul_sub]

open Classical in
theorem coordTensor_diff (g : G) (x : A ⊗[R] D) :
    coordTensor A D g (diffTensor A D g x) = x - (if g = 1 then x else 0) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split <;> abel
  | tmul a x =>
    change a ⊗ₜ[R] coord D g (diff D g x) = _
    rw [coord_diff]
    split_ifs <;> simp_all

def connecting (x : A ⊗[R] D) (hx : ∀ s, (A ⊗ D).ρ s x = x) : cocycles₁ (A ⊗ kernel D) :=
  ⟨fun g => diffTensor A D g x, by
    apply (mem_cocycles₁_def (A := A ⊗ kernel D) _).mpr
    intro s g
    rw [diffTensor_action, hx]
    abel⟩

def coefficients (d : kernel D) (g : G) : D := D.ρ g (coord D g⁻¹ d)

theorem coefficients_cycle (d : kernel D) (hd : ∑ s, (kernel D).ρ s d = 0) :
    ∑ g : G, (D.ρ g⁻¹ (coefficients D d g) - coefficients D d g) = 0 := by
  have h : ∑ g : G, coefficients D d g = 0 := by
    have h' := congrArg (coord D 1) hd
    rw [map_sum, map_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h'
    rw [coord_action, mul_one]
    rfl
  have hi (g : G) : D.ρ g⁻¹ (coefficients D d g) = coord D g⁻¹ d := by
    rw [coefficients, ← LinearMap.comp_apply, ← Rep.ρ_mul, inv_mul_cancel, map_one]
    rfl
  simp only [Finset.sum_sub_distrib, hi, h, sub_zero]
  exact (Equiv.sum_comp (Equiv.inv G) (fun t => coord D t d)).trans (coord_sum D d)

theorem coordTensor_tate (a : cocycles₂ A) (d : kernel D) (g : G) :
    coordTensor A D g (Tate.normZeroCochain A (kernel D) a d g) =
      ∑ t : G, a (g,t) ⊗ₜ[R] D.ρ g (coefficients D d t) := by
  rw [Tate.normZeroCochain, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change a (g,t) ⊗ₜ[R] coord D g ((kernel D).ρ (g*t) d) = _
  rw [coord_action, mul_inv_rev, inv_mul_cancel_right, coefficients, Rep.ρ_mul,
    LinearMap.comp_apply]

theorem diagonal_sum (a : cocycles₂ A) (d : kernel D) :
    (∑ g : G, coordTensor A D g (Tate.normZeroCochain A (kernel D) a d g)) =
      ∑ t : G, barTensor A D a 0 t (coefficients D d t) := by
  simp only [barTensor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, zero_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => coordTensor_tate A D a d g

theorem recover (a : cocycles₂ A) (x : A ⊗[R] D) (hx : ∀ s, (A ⊗ D).ρ s x = x)
    (d : kernel D) (b : A ⊗[R] kernel D)
    (he : ∀ g, (A ⊗ kernel D).ρ g b - b =
      diffTensor A D g x - Tate.normZeroCochain A (kernel D) a d g) :
    x = (∑ g : G, (A ⊗ D).ρ g (x - coordTensor A D 1 b)) -
      ∑ g : G, barTensor A D a 0 g (coefficients D d g) := by
  classical
  have hp (g : G) :
      (A ⊗ D).ρ g (x - coordTensor A D 1 b) -
        coordTensor A D g (Tate.normZeroCochain A (kernel D) a d g) =
        (if g = 1 then x else 0) - coordTensor A D g b := by
    have h := congrArg (coordTensor A D g) (he g)
    rw [map_sub, map_sub, coordTensor_action, inv_mul_cancel, coordTensor_diff] at h
    rw [map_sub, hx, show (A ⊗ D).ρ g (coordTensor A D 1 b) =
      (x - (if g = 1 then x else 0) - coordTensor A D g
        (Tate.normZeroCochain A (kernel D) a d g)) + coordTensor A D g b from
          sub_eq_iff_eq_add.mp h]
    abel
  rw [← diagonal_sum, ← Finset.sum_sub_distrib]
  simp only [hp, Finset.sum_sub_distrib]
  rw [coordTensor_sum A D b]
  simp

private theorem free_kernel [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R D]
    [Module.Finite R D] : Module.Free R (kernel D) ∧ Module.Finite R (kernel D) := by
  change Module.Free R (total D).ker ∧ Module.Finite R (total D).ker
  exact ⟨inferInstance,inferInstance⟩

section Integral

variable {M N : Rep.{u} Tate.IntegralScalar.{u} G}
  [Module.Free Tate.IntegralScalar.{u} N] [Module.Finite Tate.IntegralScalar.{u} N]

/-- Invariant tensors are sums of norms and transfers of bars of
trivial total differential. -/
theorem invariant_transfer (a : cocycles₂ M) (ha : Tate.IsTateClass M (H2π M a))
    (x : M ⊗[Tate.IntegralScalar.{u}] N) (hx : ∀ s, (M ⊗ N).ρ s x = x) :
    ∃ (v : M ⊗[Tate.IntegralScalar.{u}] N) (y : G → N),
      (∑ g : G, (N.ρ g⁻¹ (y g) - y g)) = 0 ∧
      x = (∑ g : G, (M ⊗ N).ρ g v) - ∑ g : G, barTensor M N a 0 g (y g) := by
  have : IsDomain (ULift.{u} ℤ) :=
    MulEquiv.isDomain ℤ (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toMulEquiv
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    IsPrincipalIdealRing.of_surjective
      (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm.toRingHom
      (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm.surjective
  obtain ⟨hfree,hfinite⟩ := free_kernel N
  obtain ⟨e,he,-⟩ := (finiteTensor Tate.freeTensorCup Tate.normZeroCocycle G M
    (kernel N) (H2π M a) ha).2
  obtain ⟨ξ,hξ⟩ := e.surjective (H1π _ (connecting M N x hx))
  obtain ⟨d,hd⟩ := Representation.Coinvariants.mk_surjective _ ξ.val
  obtain ⟨hn,z,hz,hz'⟩ := he a rfl ξ d hd
  obtain ⟨b,hb⟩ := (H1π_eq_iff (connecting M N x hx) z).mp (hz'.trans hξ).symm
  refine ⟨x - coordTensor M N 1 b, coefficients N d, coefficients_cycle N d hn,
    recover M N a x hx d b (fun g => ?_)⟩
  rw [← hz]
  exact congrFun hb g

end Integral

end Langlands.Stabilization.TwistedElliptic.TorusClass.Augmentation

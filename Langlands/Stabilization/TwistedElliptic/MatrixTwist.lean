import Langlands.Stabilization.TwistedElliptic.CentreTwist

/-! # A matrix lift of the twist and finiteness on the split lattice -/

noncomputable section

open Multiplicative

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open Elliptic Elliptic.GaloisTransfer Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)
  {n : ℕ}

/-- Dual torus action by precomposition with the given automorphism on cocharacters. -/
def dualTwist (z : TorusDualPoints T.choice) : TorusDualPoints T.choice :=
  z.comp T.twistX.toLinearMap.toAddMonoidHom.toMultiplicative

/-- A diagonalizable embedding of the dual torus with a matrix implementing the twist. -/
structure MatrixTwist (n : ℕ) where
  j : TorusDualPoints T.choice →* ComplexGL n
  faithful : Function.Injective j
  diagonal : ∃ (q : ComplexGL n) (w : Fin n → Adelic.X T.R.T), ∀ z,
    (q * j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ)
  lift : ComplexGL n
  conjugates : ∀ z, lift * j z * lift⁻¹ = j (T.dualTwist z)

namespace MatrixTwist

variable {T} (P : T.MatrixTwist n)

private theorem separate {X : Type} [AddCommGroup X] {x y : X}
    (h : ∀ z : Multiplicative X →* ℂˣ, z (ofAdd x) = z (ofAdd y)) : x = y := by
  by_contra hne
  obtain ⟨c,hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (sub_ne_zero.mpr hne)
  apply hc
  rw [map_sub, sub_eq_zero]
  apply circleChar_injective
  exact congrArg Additive.ofMul (h (circleChar.comp c).toMultiplicativeLeft)

private theorem row (A : ComplexGL n) (i : Fin n) : ∃ k, A.val i k ≠ 0 := by
  by_contra! hz
  have h := congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m i i) A.val_inv
  simp [Matrix.mul_apply, hz] at h

theorem weight {q : ComplexGL n} {w : Fin n → Adelic.X T.R.T}
    (hw : ∀ z, (q * P.j z * q⁻¹).val = Matrix.diagonal fun i => (z (ofAdd (w i)) : ℂ))
    (i : Fin n) : T.twistX (w i) ∈ Set.range w := by
  let A := q * P.lift * q⁻¹
  obtain ⟨k,hk⟩ := row A i
  refine ⟨k, separate fun z => Units.ext ?_⟩
  have he : A * (q * P.j z * q⁻¹) = (q * P.j (T.dualTwist z) * q⁻¹) * A := by
    rw [← P.conjugates]
    dsimp [A]
    group
  have h := congrArg (fun m : ComplexGL n => m.val i k) he
  change (A.val * (q * P.j z * q⁻¹).val) i k =
    ((q * P.j (T.dualTwist z) * q⁻¹).val * A.val) i k at h
  rw [hw, hw, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (A.val i k)] at h
  exact mul_left_cancel₀ hk h

private theorem finite_order {X : Type} [AddCommGroup X] (e : X ≃ₗ[ℤ] X) (w : Fin n → X)
    (hs : Submodule.span ℤ (Set.range w) = ⊤) (hw : ∀ i, e (w i) ∈ Set.range w) :
    IsOfFinOrder e := by
  have hp (m : ℕ) (i : Fin n) : (e ^ m) (w i) ∈ Set.range w := by
    induction m with
    | zero => rw [pow_zero]; exact Set.mem_range_self i
    | succ m ih =>
      rw [pow_succ']
      change e ((e ^ m) (w i)) ∈ _
      obtain ⟨k,hk⟩ := ih
      rw [← hk]
      exact hw k
  let f (m : ℕ) (i : Fin n) : Set.range w := ⟨_,hp m i⟩
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have eq : e ^ a = e ^ b := by
    have h : (e ^ a).toLinearMap = (e ^ b).toLinearMap :=
      LinearMap.ext_on_range hs fun i => congrArg Subtype.val (congrFun he i)
    exact LinearEquiv.ext fun x => DFunLike.congr_fun h x
  have aux (l m : ℕ) (hlt : l < m) (heq : e ^ l = e ^ m) : IsOfFinOrder e := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m-l, Nat.sub_pos_of_lt hlt, ?_⟩
    apply mul_right_cancel (b := e ^ l)
    rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, heq]
  rcases hab.lt_or_gt with h|h
  · exact aux a b h eq
  · exact aux b a h eq.symm

include P in
theorem twist_finite : IsOfFinOrder T.twistX := by
  obtain ⟨q,w,hw⟩ := P.diagonal
  exact finite_order T.twistX w (span_eq_top T.choice P.j P.faithful hw) (P.weight hw)

private theorem finite_quotient {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃ₗ[ℤ] X) (u : Y ≃ₗ[ℤ] Y) (q : X →ₗ[ℤ] Y) (hq : Function.Surjective q)
    (he : ∀ x, u (q x) = q (e x)) (hf : IsOfFinOrder e) : IsOfFinOrder u := by
  obtain ⟨m,hm,hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm, LinearEquiv.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hq y
  have h (k : ℕ) : (u ^ k) (q x) = q ((e ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change u ((u ^ k) (q x)) = q (e ((e ^ k) x))
      rw [ih, he]
  rw [h, hpow]
  rfl

variable [NumberField F]

include P in
theorem centre_finite : IsOfFinOrder T.centrePull :=
  finite_quotient T.twistX T.centrePull (T.choice.projection (AlgebraicClosure F))
    (T.choice.corootImage (AlgebraicClosure F)).mkQ_surjective T.centrePull_projection P.twist_finite

include P in
theorem split_finite : IsOfFinOrder T.splitPull :=
  finite_quotient T.centrePull T.splitPull T.centreSplitMap T.centreSplitMap_surjective
    T.splitPull_apply P.centre_finite

private theorem semisimple {X : Type} [AddCommGroup X] [Module.IsTorsionFree ℤ X]
    (e : X ≃ₗ[ℤ] X) (hf : IsOfFinOrder e) :
    let d := e.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0 := by
  intro d x hx
  obtain ⟨m,hm,hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hfixed : e (d x) = d x := sub_eq_zero.mp hx
  have h (k : ℕ) : (e ^ k) x = x + k • d x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change e ((e ^ k) x) = _
      rw [ih, map_add, map_nsmul, hfixed, succ_nsmul]
      change e x + k • d x = x + (k • d x + (e x - x))
      abel
  have hz : (m : ℤ) • d x = 0 := by
    rw [natCast_zsmul]
    exact add_left_cancel (a := x) (by rw [← h, hpow, add_zero]; rfl)
  exact (smul_eq_zero_iff_right (Int.ofNat_ne_zero.mpr hm.ne')).mp hz

include P in
theorem split_semisimple :
    let d := T.splitPull.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0 :=
  semisimple T.splitPull P.split_finite

end MatrixTwist

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

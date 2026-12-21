import Langlands.Stabilization.StandardModel.ParameterImage

/-! # The action of twisted centralizers on ordinary components -/

noncomputable section

namespace Langlands.Stabilization.StandardModel.ParameterImage

open Coefficient Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u v

variable {W : Type u} [Group W] {P : Type v} [Group P]
  {L : MatrixLGroup W} (ψ : ParameterImage L P)

/-- Normalizers of the matrix L-group that centralize the parameter. -/
def liftGroup : Subgroup (ComplexGL L.n) :=
  (Subgroup.normalizer (L.group : Set _)).comap (MonoidHom.inl _ W) ⊓
    Subgroup.centralizer (Set.range ψ.matrix)

theorem centralizer_le_liftGroup : ψ.centralizer ≤ ψ.liftGroup :=
  fun _ hx => ⟨Subgroup.le_normalizer hx.1, hx.2⟩

private theorem conj_dual (x : ψ.liftGroup) {g : ComplexGL L.n} (hg : g ∈ L.dual) :
    x.val * g * x.val⁻¹ ∈ L.dual := by
  change MonoidHom.inl _ W _ ∈ L.group
  rw [map_mul, map_mul, map_inv]
  exact (Subgroup.mem_normalizer_iff.mp x.property.1 _).mp hg

private theorem conj_centralizer (x : ψ.liftGroup) {g : ComplexGL L.n}
    (hg : g ∈ ψ.centralizer) : x.val * g * x.val⁻¹ ∈ ψ.centralizer := by
  let C := Subgroup.centralizer (Set.range ψ.matrix)
  exact ⟨ψ.conj_dual x hg.1, C.mul_mem (C.mul_mem x.property.2 hg.2) (C.inv_mem x.property.2)⟩

/-- Conjugation on the unbarred parameter centralizer. -/
def liftConj (x : ψ.liftGroup) : MulAut ψ.centralizer where
  toFun g := ⟨_, ψ.conj_centralizer x g.property⟩
  invFun g := ⟨_, ψ.conj_centralizer x⁻¹ g.property⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' g h := Subtype.ext (by simp [mul_assoc])

@[simp] theorem liftConj_val (x : ψ.liftGroup) (g : ψ.centralizer) :
    (ψ.liftConj x g).val = x.val * g.val * x.val⁻¹ := rfl

private theorem conj_scalars (x : ψ.liftGroup) {g : ψ.centralizer} (hg : g ∈ ψ.scalars) :
    ψ.liftConj x g ∈ ψ.scalars := by
  change g.val ∈ fixedG L.untwisted at hg
  refine ⟨ψ.conj_dual x hg.1, ?_⟩
  let i := MonoidHom.inl (ComplexGL L.n) W
  change i (x.val * g.val * x.val⁻¹) ∈ Subgroup.centralizer (L.group : Set _)
  rw [map_mul, map_mul, map_inv]
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  have hy' : (i x.val)⁻¹ * y * i x.val ∈ L.group := by
    have hm : i x.val ∈ Subgroup.normalizer (L.group : Set _) := x.property.1
    simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hm) y).mp hy
  have he : ((i x.val)⁻¹ * y * i x.val) * i g.val =
      i g.val * ((i x.val)⁻¹ * y * i x.val) :=
    Subgroup.mem_centralizer_iff.mp hg.2 _ hy'
  calc
    _ = i x.val * (((i x.val)⁻¹ * y * i x.val) * i g.val) * (i x.val)⁻¹ := by group
    _ = _ := by rw [he]; group

private theorem liftConj_kernel_le (x : ψ.liftGroup) :
    ψ.componentKernel ≤ ψ.componentKernel.comap (ψ.liftConj x : ψ.centralizer →* _) := by
  apply sup_le
  · intro g hg
    have hc : Continuous (ψ.liftConj x) := by
      apply Continuous.subtype_mk
      change Continuous fun g : ψ.centralizer => x.val * g.val * x.val⁻¹
      fun_prop
    have hm := hc.mapsTo_connectedComponent 1 hg
    rw [map_one] at hm
    exact (le_sup_left : Subgroup.connectedComponentOfOne ψ.centralizer ≤ ψ.componentKernel) hm
  · intro g hg
    exact (le_sup_right : ψ.scalars ≤ ψ.componentKernel) (ψ.conj_scalars x hg)

theorem liftConj_kernel (x : ψ.liftGroup) :
    ψ.componentKernel.map (ψ.liftConj x : ψ.centralizer →* _) = ψ.componentKernel := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (ψ.liftConj_kernel_le x)) ?_
  intro g hg
  exact ⟨ψ.liftConj x⁻¹ g, ψ.liftConj_kernel_le x⁻¹ hg, (ψ.liftConj x).apply_symm_apply g⟩

/-- Induced conjugation on the quotient by the identity component and fixed centre. -/
def liftAction : ψ.liftGroup →* MulAut ψ.Components where
  toFun x := QuotientGroup.congr _ _ (ψ.liftConj x) (ψ.liftConj_kernel x)
  map_one' := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change ψ.proj (ψ.liftConj 1 g) = ψ.proj g
      congr 1
      exact Subtype.ext (by simp)
  map_mul' x y := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      change ψ.proj (ψ.liftConj (x * y) g) = ψ.proj (ψ.liftConj x (ψ.liftConj y g))
      congr 1
      exact Subtype.ext (by simp [mul_assoc])

@[simp] theorem liftAction_proj (x : ψ.liftGroup) (g : ψ.centralizer) :
    ψ.liftAction x (ψ.proj g) = ψ.proj (ψ.liftConj x g) := rfl

@[simp] theorem liftAction_s (x : ψ.liftGroup) : ψ.liftAction x ψ.s = ψ.s := by
  rw [s, liftAction_proj]
  apply congrArg ψ.proj
  apply Subtype.ext
  have he : ψ.distinguished.val * x.val = x.val * ψ.distinguished.val :=
    Subgroup.mem_centralizer_iff.mp x.property.2 _ ⟨(1, -1), rfl⟩
  rw [liftConj_val, ← he, mul_inv_cancel_right]

theorem liftAction_inner (x : ψ.liftGroup) (hx : x.val ∈ ψ.centralizer)
    (q : ψ.Components) :
    ψ.liftAction x q = ψ.proj ⟨x.val, hx⟩ * q * (ψ.proj ⟨x.val, hx⟩)⁻¹ := by
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change ψ.proj (ψ.liftConj x g) = _ * ψ.proj g * _
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl

theorem liftAction_eq_one (hcomm : ∀ a b : ψ.Components, a * b = b * a)
    (x : ψ.liftGroup) (hx : x.val ∈ ψ.centralizer) : ψ.liftAction x = 1 := by
  apply MulEquiv.ext
  intro q
  rw [liftAction_inner ψ x hx, hcomm _ q, mul_inv_cancel_right]
  rfl

theorem liftAction_eq_of_twisted (hcomm : ∀ a b : ψ.Components, a * b = b * a)
    {θ : ComplexGL L.n} (x y : ψ.liftGroup) (hx : x.val ∈ ψ.twisted θ)
    (hy : y.val ∈ ψ.twisted θ) : ψ.liftAction x = ψ.liftAction y := by
  have hxy : (x * y⁻¹ : ψ.liftGroup).val ∈ ψ.centralizer := by
    refine ⟨?_, (x * y⁻¹ : ψ.liftGroup).property.2⟩
    simpa [mul_assoc] using L.dual.mul_mem hx.1 (L.dual.inv_mem hy.1)
  have he := ψ.liftAction_eq_one hcomm _ hxy
  rwa [map_mul, map_inv, mul_inv_eq_one] at he

theorem liftAction_sq (hcomm : ∀ a b : ψ.Components, a * b = b * a)
    (x : ψ.liftGroup) (hsq : x.val ^ 2 ∈ L.dual) : ψ.liftAction x ^ 2 = 1 := by
  rw [← map_pow]
  exact ψ.liftAction_eq_one hcomm _ ⟨hsq, (x ^ 2 : ψ.liftGroup).property.2⟩

variable (T : TwistedMatrixLGroup W) (φ : ParameterImage T.toMatrixLGroup P)

theorem twisted_le_liftGroup : φ.twisted T.twist ⊆ (φ.liftGroup : Set _) := by
  intro x hx
  let i := MonoidHom.inl (ComplexGL T.n) W
  have ht : i T.twist ∈ Subgroup.normalizer (T.group : Set _) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    refine ⟨T.twist_conj y, fun hy => ?_⟩
    have h := T.twist_conj_inv _ hy
    change (i T.twist)⁻¹ * (i T.twist * y * (i T.twist)⁻¹) * i T.twist ∈ T.group at h
    simpa [mul_assoc] using h
  have hm : i (x * T.twist⁻¹) ∈ T.group := hx.1
  have hn : i (x * T.twist⁻¹) * i T.twist ∈ Subgroup.normalizer (T.group : Set _) :=
    Subgroup.mul_mem _ (Subgroup.le_normalizer hm) ht
  rw [← map_mul, inv_mul_cancel_right] at hn
  exact ⟨hn, hx.2⟩

/-- Action of a member of the parameter bitorsor by conjugation on ordinary components. -/
def twistedAction (x : φ.twisted T.twist) : MulAut φ.Components :=
  φ.liftAction ⟨x.val, twisted_le_liftGroup T φ x.property⟩

theorem twistedAction_eq (hcomm : ∀ a b : φ.Components, a * b = b * a)
    (x y : φ.twisted T.twist) : twistedAction T φ x = twistedAction T φ y :=
  φ.liftAction_eq_of_twisted hcomm _ _ x.property y.property

theorem twistedAction_sq (hcomm : ∀ a b : φ.Components, a * b = b * a)
    (ht : T.twist ^ 2 ∈ T.dual) (x : φ.twisted T.twist) :
    twistedAction T φ x ^ 2 = 1 := by
  let g : φ.liftGroup := ⟨x.val, twisted_le_liftGroup T φ x.property⟩
  apply φ.liftAction_sq hcomm g
  have h : g.val * T.twist⁻¹ ∈ T.dual := x.property.1
  have he : g.val ^ 2 =
      g.val * (g.val * T.twist⁻¹) * g.val⁻¹ * (g.val * T.twist⁻¹) * T.twist ^ 2 := by
    simp [pow_two, mul_assoc]
  rw [he]
  exact T.dual.mul_mem (T.dual.mul_mem (φ.conj_dual g h) h) ht

end Langlands.Stabilization.StandardModel.ParameterImage

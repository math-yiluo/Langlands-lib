import Langlands.Stabilization.StandardModel.ExponentialPolynomials
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Compatible logarithms on a finitely generated torsion-free group -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ExponentialPolynomials

variable {Γ : Subgroup ℂˣ}

theorem integral_basis (hfg : Γ.FG) (ht : ∀ a ∈ Γ, IsOfFinOrder a → a = 1) :
    ∃ d : ℕ, Nonempty (Additive Γ ≃ₗ[ℤ] (Fin d → ℤ)) := by
  let _ : HasUniqueDiv (Additive Γ) := by
    constructor
    intro n hn a b hab
    have he : a.toMul.val ^ n = b.toMul.val ^ n :=
      congrArg (fun x : Additive Γ => x.toMul.val) hab
    have h := ht _ (Γ.div_mem a.toMul.property b.toMul.property)
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, by rw [div_pow,he,div_self']⟩)
    exact Additive.toMul.injective (Subtype.ext (div_eq_one.mp h))
  let _ : Module.Finite ℤ (Additive Γ) := Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp ((Group.fg_iff_subgroup_fg Γ).mpr hfg))
  exact ⟨_,⟨(Module.finBasis ℤ (Additive Γ)).equivFun⟩⟩

theorem logarithms (hfg : Γ.FG)
    (ht : ∀ a ∈ Γ, IsOfFinOrder a → a = 1) : Nonempty (Logarithms Γ) := by
  obtain ⟨d,⟨e⟩⟩ := integral_basis hfg ht
  let b := (Pi.basisFun ℤ (Fin d)).map e.symm
  let l : Additive Γ →ₗ[ℤ] ℂ := b.constr ℤ (fun i => Complex.log (b i).toMul.val.val)
  have e (x : Additive Γ) : Complex.exp (l x) = x.toMul.val.val := by
    have hx : x ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [show l (b i) = Complex.log (b i).toMul.val.val from b.constr_basis ℤ _ i]
      exact Complex.exp_log (b i).toMul.val.ne_zero
    | zero => simp
    | add x y _ _ ex ey => rw [map_add, Complex.exp_add, ex, ey]; rfl
    | smul k x _ ex =>
      rw [map_smul, zsmul_eq_mul, Complex.exp_int_mul, ex, toMul_zsmul,
        Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val]
  exact ⟨⟨fun a => l (Additive.ofMul a), fun a b => map_add l _ _, fun a => e _⟩⟩

end Langlands.Stabilization.StandardModel.ExponentialPolynomials

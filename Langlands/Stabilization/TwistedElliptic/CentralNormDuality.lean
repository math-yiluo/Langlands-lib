import Langlands.ClassFieldTheory.Local.Cohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Invariant integral forms and the norm lattice -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CentralNorm

open Module ClassFieldTheory.Local

variable {Γ M : Type*} [Group Γ] [AddCommGroup M] (ρ : Representation ℤ Γ M)

/-- Integral linear forms invariant under the given representation. -/
def forms : Submodule ℤ (Dual ℤ M) where
  carrier := {f | ∀ g x, f (ρ g x) = f x}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg s x
    simp only [LinearMap.add_apply, hf s x, hg s x]
  smul_mem' := by
    intro a f hf s x
    simp only [LinearMap.smul_apply, hf s x]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The invariant forms are the kernel of a map to a torsion-free group.
Splitting off the image extends an integral functional on these forms to the whole dual. -/
theorem exists_eval (a : Dual ℤ (forms ρ)) :
    ∃ x : M, ∀ χ : forms ρ, χ.val x = a χ := by
  let d : Dual ℤ M →ₗ[ℤ] (Γ → Dual ℤ M) :=
    LinearMap.pi fun g => (ρ g).dualMap - LinearMap.id
  have hd (χ : Dual ℤ M) : d χ = 0 ↔ χ ∈ forms ρ := by
    constructor
    · intro h g x
      exact sub_eq_zero.mp (show χ (ρ g x) - χ x = 0 from LinearMap.congr_fun (congrFun h g) x)
    · intro h
      funext g
      apply LinearMap.ext
      exact fun x => sub_eq_zero.mpr (h g x)
  have : Module.Free ℤ (LinearMap.range d) :=
    (Module.free_iff_isTorsionFree (R := ℤ) (M := LinearMap.range d)).mpr inferInstance
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective d.rangeRestrict
    (LinearMap.range_eq_top.mpr d.surjective_rangeRestrict)
  let r : Dual ℤ M →ₗ[ℤ] forms ρ :=
    (LinearMap.id - s.comp d.rangeRestrict).codRestrict (forms ρ) (by
      intro χ
      apply (hd _).mp
      change d (χ - s (d.rangeRestrict χ)) = 0
      rw [map_sub, sub_eq_zero]
      exact (congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict χ))).symm)
  have hr (χ : forms ρ) : r χ.val = χ := by
    apply Subtype.ext
    change χ.val - s (d.rangeRestrict χ.val) = χ.val
    have he : d.rangeRestrict χ.val = 0 := Subtype.ext ((hd χ.val).mpr χ.property)
    rw [he, map_zero, sub_zero]
  exact ⟨(evalEquiv ℤ M).symm (a.comp r), fun χ => by
    rw [apply_evalEquiv_symm_apply, LinearMap.comp_apply, hr]⟩

variable [Fintype Γ]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem eval_norm (x : M) (χ : forms ρ) :
    χ.val (ρ.norm x) = Fintype.card Γ • χ.val x := by
  have h (g : Γ) : χ.val (ρ g x) = χ.val x := χ.property g x
  simp only [Representation.norm, LinearMap.sum_apply, map_sum, h, Finset.sum_const,
    Finset.card_univ]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem norm_of_fixed {y : M} (hy : ∀ g, ρ g y = y) :
    ρ.norm y = Fintype.card Γ • y := by
  simp only [Representation.norm, LinearMap.sum_apply, hy, Finset.sum_const, Finset.card_univ]

/-- Norms are detected by divisibility of all invariant integral evaluations. -/
theorem norm_iff {y : M} (hy : ∀ g, ρ g y = y) :
    (∃ x : M, ρ.norm x = y) ↔ ∀ χ : forms ρ, (Fintype.card Γ : ℤ) ∣ χ.val y := by
  constructor
  · rintro ⟨x, rfl⟩ χ
    exact ⟨χ.val x, by rw [eval_norm, nsmul_eq_mul]⟩
  · intro h
    choose b hb using h
    have hn : (Fintype.card Γ : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    let a : Dual ℤ (forms ρ) := {
      toFun := b
      map_add' := fun f g => by
        apply mul_left_cancel₀ hn
        rw [mul_add, ← hb, ← hb, ← hb]
        rfl
      map_smul' := fun n f => by
        change b (n • f) = n * b f
        apply mul_left_cancel₀ hn
        rw [mul_left_comm, ← hb, ← hb]
        rfl }
    obtain ⟨x, hx⟩ := exists_eval ρ a
    have he (f : forms ρ) : f.val (ρ.norm x) = f.val y := by
      rw [eval_norm, nsmul_eq_mul, hx]
      exact (hb f).symm
    refine ⟨x, (evalEquiv ℤ M).injective ?_⟩
    apply LinearMap.ext
    intro f
    let t : forms ρ := ⟨f.comp ρ.norm, fun g z => by
      simp only [LinearMap.comp_apply, Representation.norm_self_apply]⟩
    have ht := he t
    change f (ρ.norm (ρ.norm x)) = f (ρ.norm y) at ht
    rw [norm_of_fixed ρ (fun g => ρ.self_norm_apply g x), norm_of_fixed ρ hy,
      map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at ht
    exact mul_left_cancel₀ hn ht

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem frac_zero_iff (z : ℤ) :
    rationalClass ((z : ℚ) / Fintype.card Γ) = 0 ↔ (Fintype.card Γ : ℤ) ∣ z := by
  have hn : (Fintype.card Γ : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Langlands.ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have he := (eq_div_iff hn).mp hk
    rw [mul_comm] at he
    exact_mod_cast he.symm
  · rintro ⟨k, rfl⟩
    exact ⟨k, (eq_div_iff hn).mpr (by rw [Int.cast_mul, Int.cast_natCast, mul_comm])⟩

/-- Evaluation at a rational multiple of a lattice point, taken modulo integers. -/
def fraction (d : ℕ) (x : M) : forms ρ →+ RationalModIntegers where
  toFun χ := rationalClass ((χ.val x : ℚ) / d)
  map_zero' := by simp
  map_add' χ ψ := by
    change rationalClass (((χ.val x + ψ.val x : ℤ) : ℚ) / d) = _
    rw [Int.cast_add, add_div, map_add]

theorem fraction_eq_zero_iff {y : M} (hy : ∀ g, ρ g y = y) :
    fraction ρ (Fintype.card Γ) y = 0 ↔ ∃ x, ρ.norm x = y := by
  rw [norm_iff ρ hy]
  exact ⟨fun h χ => (frac_zero_iff (Γ := Γ) _).mp (DFunLike.congr_fun h χ),
    fun h => AddMonoidHom.ext fun χ => (frac_zero_iff (Γ := Γ) _).mpr (h χ)⟩

/-- A common denominator for the images of a finite basis gives an integral functional. -/
theorem lift_fraction {A : Type*} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]
    (f : A →+ RationalModIntegers) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : Dual ℤ A, ∀ x, rationalClass ((a x : ℚ) / d) = f x := by
  classical
  let b := Free.chooseBasis ℤ A
  choose q hq using (fun i => show ∃ q : ℚ, rationalClass q = f (b i) from
    QuotientAddGroup.mk_surjective (f (b i)))
  let d := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  choose c hc using (fun i => show (q i).den ∣ d from
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i))
  let a : Dual ℤ A := b.constr ℤ fun i => (q i).num * c i
  let g : A →+ RationalModIntegers := {
    toFun x := rationalClass ((a x : ℚ) / d)
    map_zero' := by simp
    map_add' := fun x y => by rw [map_add, Int.cast_add, add_div, map_add] }
  have he : g.toIntLinearMap = f.toIntLinearMap := by
    apply b.ext
    intro i
    change rationalClass ((a (b i) : ℚ) / d) = f (b i)
    rw [← hq]
    congr 1
    have hd' : (d : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hd']
    simp only [a, Basis.constr_basis, Int.cast_mul, Int.cast_natCast]
    rw [hc i, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
  exact ⟨d, hd, a, fun x => LinearMap.congr_fun he x⟩

/-- Every character of the invariant forms with values in `ℚ/ℤ` comes from
an invariant lattice point divided by a positive integer. -/
theorem fraction_surjective (f : forms ρ →+ RationalModIntegers) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : M, (∀ g, ρ g y = y) ∧ fraction ρ d y = f := by
  have : Module.Free ℤ (forms ρ) :=
    (Module.free_iff_isTorsionFree (R := ℤ) (M := forms ρ)).mpr inferInstance
  obtain ⟨d, hd, a, ha⟩ := lift_fraction f
  obtain ⟨x, hx⟩ := exists_eval ρ a
  refine ⟨Fintype.card Γ * d, Nat.mul_pos Fintype.card_pos hd, ρ.norm x,
    fun g => ρ.self_norm_apply g x, AddMonoidHom.ext fun χ => ?_⟩
  change rationalClass ((χ.val (ρ.norm x) : ℚ) / ↑(Fintype.card Γ * d)) = f χ
  have hn : (Fintype.card Γ : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eval_norm, hx, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_left _ _ hn, ha]

end Langlands.Stabilization.TwistedElliptic.CentralNorm

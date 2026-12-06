module

import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Presentations of symmetric and exterior powers from a presentation of the module

Let `R` be a commutative ring and `M` an `R`-module. For `n ≥ 0`, the `n`-th symmetric power
`Symⁿ_R(M)` is the degree-`n` graded piece of the symmetric algebra `Sym_R(M)`, and the `n`-th
exterior power `⋀ⁿ_R(M)` is the degree-`n` graded piece of the exterior algebra `⋀_R(M)`. Both
are functorial: an `R`-module homomorphism `f : M → N` induces `Symⁿ(f)` and `⋀ⁿ(f)`.

## Main results

Let `M₂ --g--> M₁ --f--> M → 0` be an exact sequence of `R`-modules, so `f` is surjective and
`im g = ker f`, and fix `n ≥ 1`. Then there are exact sequences

* `M₂ ⊗ Sym^{n-1}(M₁) --α--> Symⁿ(M₁) --Symⁿ(f)--> Symⁿ(M) → 0`, with `Symⁿ(f)` surjective and
  `α (m₂ ⊗ (y₁⋯y_{n-1})) = g(m₂) · y₁⋯y_{n-1}`;
* `M₂ ⊗ ⋀^{n-1}(M₁) --β--> ⋀ⁿ(M₁) --⋀ⁿ(f)--> ⋀ⁿ(M) → 0`, with `⋀ⁿ(f)` surjective and
  `β (m₂ ⊗ (y₁∧⋯∧y_{n-1})) = g(m₂) ∧ y₁ ∧ ⋯ ∧ y_{n-1}`.

## Implementation notes

The index is reindexed as `n = k + 1` with `k ≥ 0`, which is equivalent to `n ≥ 1` and avoids
natural-number subtraction; then `Sym^{n-1} = Sym^k` and `⋀^{n-1} = ⋀^k`.

The exterior power `⋀[R]^n M` is Mathlib's `exteriorPower`, the `n`-th power of
`LinearMap.range (ExteriorAlgebra.ι R)` inside `ExteriorAlgebra R M`, i.e. the degree-`n` graded
piece. The symmetric power is modelled analogously as the `n`-th power of
`LinearMap.range (SymmetricAlgebra.ι R M)` inside `SymmetricAlgebra R M`.

The functorial map on exterior powers is `exteriorPower.map`; the functorial map on symmetric
powers is built as the restriction of the induced algebra homomorphism on symmetric algebras.

Both `α` and `β` are "apply `g` to the first factor, then multiply (respectively wedge) in the
symmetric (respectively exterior) algebra".
-/

@[expose] public section

open scoped TensorProduct

/-! ## Symmetric powers -/

namespace SymPow

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The functorial algebra homomorphism on symmetric algebras induced by `f : M →ₗ[R] N`. -/
noncomputable def symAlgMap (f : M →ₗ[R] N) :
    SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι R N).comp f)

/-- On degree-`1` generators, `Sym(f)` sends `x` to `f x`, i.e. `Sym^n(f)`
sends `x₁⋯xₙ` to `f(x₁)⋯f(xₙ)`. -/
theorem symAlgMap_ι (f : M →ₗ[R] N) (m : M) :
    symAlgMap f (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R N (f m) := by
  simp [symAlgMap, SymmetricAlgebra.lift_ι_apply]

section Functoriality

variable {P : Type*} [AddCommMonoid P] [Module R P]

end Functoriality

/-- The `n`-th symmetric power `Sym^n_R(M)`: the degree-`n` graded piece of the
symmetric algebra, i.e. the `n`-th power of the degree-`1` part. -/
abbrev symmetricPower (n : ℕ) (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Submodule R (SymmetricAlgebra R M) :=
  (LinearMap.range (SymmetricAlgebra.ι R M)) ^ n

section SymMapFunctoriality

variable {P : Type*} [AddCommMonoid P] [Module R P]

end SymMapFunctoriality

variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- Multiplying a degree-`1` element `ι m` by a degree-`k` element lands in degree `k+1`. -/
theorem mul_mem_succ (k : ℕ) (m : M₁) (y : symmetricPower k R M₁) :
    SymmetricAlgebra.ι R M₁ m * (y : SymmetricAlgebra R M₁) ∈ symmetricPower (k+1) R M₁ := by
  unfold symmetricPower
  rw [pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) y.property

/-- The bilinear map `(m₂, y) ↦ ι(g m₂) * y` into `Sym^{k+1}(M₁)`. -/
noncomputable def symMulMapBil (k : ℕ) (g : M₂ →ₗ[R] M₁) :
    M₂ →ₗ[R] symmetricPower k R M₁ →ₗ[R] symmetricPower (k+1) R M₁ where
  toFun m₂ :=
    { toFun := fun y => ⟨SymmetricAlgebra.ι R M₁ (g m₂) * (y : SymmetricAlgebra R M₁),
        mul_mem_succ k (g m₂) y⟩
      map_add' := by intro y z; ext; simp [mul_add]
      map_smul' := by intro c y; ext; simp }
  map_add' := by intro a b; ext y; simp [map_add, add_mul]
  map_smul' := by intro c a; ext y; simp [map_smul]

end SymPow

/-- A conditional element `if p then a else 0` lies in `S` once `a ∈ S` whenever `p` holds. -/
private theorem ite_zero_mem {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (S : Submodule R A) {p : Prop} [Decidable p] {a : A} (h : p → a ∈ S) :
    (if p then a else 0) ∈ S :=
  ite_mem.2 ⟨h, fun _ => S.zero_mem⟩

/-! ### The degree map and the section map for symmetric algebras

The degree-tracking algebra map `degreeMap : Sym(M₁) → Sym(M₁)[X]`, sending `ι m ↦ C(ι m)·X`,
and the section algebra map `sectionAlgHom : Sym(M) → Sym(M₁)/I`, where `I` is the ideal
generated by `ι(range g)`. -/

namespace SymPow

section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

open Polynomial

/-- The degree-tracking linear map `m ↦ C(ι m) * X`. -/
noncomputable def degreeMapLin : M →ₗ[R] Polynomial (SymmetricAlgebra R M) :=
  (LinearMap.mulRight R (Polynomial.X : Polynomial (SymmetricAlgebra R M))).comp
    ((Polynomial.CAlgHom.toLinearMap).comp (SymmetricAlgebra.ι R M))

/-- The degree-tracking algebra map `degreeMap : Sym(M) → Sym(M)[X]`, `ι m ↦ C(ι m)·X`.
On a degree-`d` element `w`, `degreeMap w = C w · X^d`. -/
noncomputable def degreeMap : SymmetricAlgebra R M →ₐ[R] Polynomial (SymmetricAlgebra R M) :=
  SymmetricAlgebra.lift degreeMapLin

/-- `degreeMap` sends a degree-`1` generator `ι m` to `C (ι m) * X`. -/
theorem degreeMap_ι (m : M) : degreeMap (SymmetricAlgebra.ι R M m)
    = Polynomial.C (SymmetricAlgebra.ι R M m) * Polynomial.X := by
  rw [degreeMap, SymmetricAlgebra.lift_ι_apply, degreeMapLin, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    Polynomial.CAlgHom_apply]

/-- On degree-`d` elements, `degreeMap w = C w · X^d`. -/
theorem degreeMap_eq_of_mem (d : ℕ) (w : SymmetricAlgebra R M) (hw : w ∈ symmetricPower d R M) :
    degreeMap w = Polynomial.C w * Polynomial.X ^ d := by
  induction d generalizing w with
  | zero =>
    rw [symmetricPower, pow_zero, Submodule.mem_one] at hw
    obtain ⟨r, rfl⟩ := hw
    simp
  | succ n ih =>
    rw [symmetricPower, pow_succ'] at hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · rintro _ ⟨x, rfl⟩ b hb
      rw [map_mul, degreeMap_ι, ih b hb, Polynomial.C_mul, pow_succ]
      ring
    · intro x y hx hy
      rw [map_add, hx, hy, map_add, add_mul]

/-- The symmetric algebra is generated as an `R`-algebra by the image of `ι`. -/
theorem adjoin_range_ι :
    Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι m => exact Algebra.subset_adjoin ⟨m, rfl⟩
  | mul a b ha hb => exact mul_mem ha hb
  | add a b ha hb => exact add_mem ha hb

/-- The degree-`i` coefficient of `degreeMap a` lies in `Sym^i`. -/
theorem coeff_degreeMap_mem (a : SymmetricAlgebra R M) (i : ℕ) :
    (degreeMap a).coeff i ∈ symmetricPower i R M := by
  have hmem : a ∈ Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M)) := by
    rw [adjoin_range_ι]; trivial
  induction hmem using Algebra.adjoin_induction generalizing i with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [degreeMap_ι, Polynomial.coeff_C_mul_X]
    refine ite_zero_mem _ fun h => ?_
    rw [h, symmetricPower, pow_one]; exact ⟨m, rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    refine ite_zero_mem _ fun h => ?_
    rw [h, symmetricPower, pow_zero, Submodule.mem_one]
    exact ⟨r, rfl⟩
  | add x y hx hy ihx ihy =>
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (ihx i) (ihy i)
  | mul x y hx hy ihx ihy =>
    rw [map_mul, Polynomial.coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨p, q⟩ hpq
    replace hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [← hpq, symmetricPower, pow_add]
    exact Submodule.mul_mem_mul (ihx p) (ihy q)

variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- The ideal of `Sym(M₁)` generated by `ι(range g)`. -/
noncomputable def rangeIdeal (g : M₂ →ₗ[R] M₁) : Ideal (SymmetricAlgebra R M₁) :=
  Ideal.span (Set.range (fun a : M₂ => SymmetricAlgebra.ι R M₁ (g a)))

/-- `ι v` lies in the ideal `rangeIdeal g` whenever `v` is in the range of `g`. -/
theorem ι_mem_rangeIdeal (g : M₂ →ₗ[R] M₁) {v : M₁} (hv : v ∈ LinearMap.range g) :
    SymmetricAlgebra.ι R M₁ v ∈ rangeIdeal g := by
  obtain ⟨a, rfl⟩ := hv; exact Ideal.subset_span ⟨a, rfl⟩

/-- The degree-`1` submodule `ι (g M₂)`. -/
noncomputable abbrev rangeSubmodule (g : M₂ →ₗ[R] M₁) : Submodule R (SymmetricAlgebra R M₁) :=
  LinearMap.range ((SymmetricAlgebra.ι R M₁).comp g)

/-- Multiplying `P * Sym^e` by `Sym^p` gives `P * Sym^{p+e}`, for any submodule `P`. -/
theorem sym_mul_le (P : Submodule R (SymmetricAlgebra R M₁)) (p e : ℕ) :
    symmetricPower p R M₁ * (P * symmetricPower e R M₁) =
      P * symmetricPower (p+e) R M₁ := by
  rw [mul_left_comm, ← pow_add]

/-- The graded decomposition of ideal elements: an element of `I` has no degree-`0` part, and its
degree-`(d+1)` part lies in `rangeSubmodule * Sym^d`. -/
theorem rangeIdeal_degree (g : M₂ →ₗ[R] M₁) {z : SymmetricAlgebra R M₁} (hz : z ∈ rangeIdeal g) :
    (degreeMap z).coeff 0 = 0 ∧
      ∀ d : ℕ, (degreeMap z).coeff (d+1) ∈ rangeSubmodule g * symmetricPower d R M₁ := by
  rw [rangeIdeal] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [degreeMap_ι]
    refine ⟨by simp, fun d => ?_⟩
    rw [Polynomial.coeff_C_mul_X]
    refine ite_zero_mem _ fun h => ?_
    obtain rfl := Nat.succ.inj h
    rw [symmetricPower, pow_zero, Submodule.mul_one]
    exact LinearMap.mem_range_self _ a
  | zero => simp
  | add x y hx hy ihx ihy =>
    refine ⟨?_, ?_⟩
    · rw [map_add, Polynomial.coeff_add, ihx.left, ihy.left, add_zero]
    · intro d
      rw [map_add degreeMap, Polynomial.coeff_add]
      exact Submodule.add_mem _ (ihx.right d) (ihy.right d)
  | smul a x hx ih =>
    rw [smul_eq_mul, map_mul]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero, ih.left, mul_zero]
    · intro d
      rw [Polynomial.coeff_mul]
      apply Submodule.sum_mem
      rintro ⟨p, q⟩ hpq
      replace hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      rcases q with _ | e
      · rw [ih.left, mul_zero]
        exact Submodule.zero_mem _
      · rw [← show p + e = d by omega]
        exact (sym_mul_le (rangeSubmodule g) p e).le
          (Submodule.mul_mem_mul (coeff_degreeMap_mem a p) (ih.right e))

end

section

variable {R M M₁ M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Two lifts of the same element have equal `ι`-image mod `I` when `ker f ≤ range g`. -/
theorem mk_ι_eq (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hexact : LinearMap.ker f ≤ LinearMap.range g) {u v : M₁} (huv : f u = f v) :
    Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ u)
      = Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ v) := by
  rw [Ideal.Quotient.eq, ← map_sub]; apply ι_mem_rangeIdeal
  apply hexact
  rw [LinearMap.mem_ker, map_sub, huv, sub_self]

/-- The quotient map `Sym(M₁) → Sym(M₁)/I` is `R`-linear. -/
theorem mk_smul (g : M₂ →ₗ[R] M₁) (c : R) (x : SymmetricAlgebra R M₁) :
    c • Ideal.Quotient.mk (rangeIdeal g) x = Ideal.Quotient.mk (rangeIdeal g) (c • x) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, map_smul]

/-- The well-defined linear "section" `M → Sym(M₁)/I` (via a set-theoretic section of `f`). -/
noncomputable def phiMap (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    M →ₗ[R] (SymmetricAlgebra R M₁ ⧸ rangeIdeal g) where
  toFun m := Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ (Function.surjInv hf m))
  map_add' a b := by
    have hf' : ∀ x, f (Function.surjInv hf x) = x := Function.rightInverse_surjInv hf
    rw [← map_add, ← map_add]; exact mk_ι_eq g f hexact (by rw [hf', map_add, hf', hf'])
  map_smul' c a := by
    simp only [RingHom.id_apply]
    have hf' : ∀ x, f (Function.surjInv hf x) = x := Function.rightInverse_surjInv hf
    rw [mk_smul, ← map_smul]; exact mk_ι_eq g f hexact (by rw [hf', map_smul, hf'])

/-- `phiMap` sends `m` to the class of `ι (surjInv f m)` in `Sym(M₁)/I`. -/
theorem phiMap_apply (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (m : M) :
    phiMap g f hf hexact m
      = Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ (Function.surjInv hf m)) := rfl

/-- The section algebra map `Ψ : Sym(M) → Sym(M₁)/I`. -/
noncomputable def sectionAlgHom (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    SymmetricAlgebra R M →ₐ[R] (SymmetricAlgebra R M₁ ⧸ rangeIdeal g) :=
  SymmetricAlgebra.lift (phiMap g f hf hexact)

/-- `Ψ` sends a degree-`1` generator `ι m` to `phiMap m`. -/
theorem sectionAlgHom_ι (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (m : M) :
    sectionAlgHom g f hf hexact (SymmetricAlgebra.ι R M m) = phiMap g f hf hexact m := by
  unfold sectionAlgHom; rw [SymmetricAlgebra.lift_ι_apply]

/-- The composite `Ψ ∘ (symAlgMap f)` is the quotient map `Sym(M₁) → Sym(M₁)/I`. -/
theorem sectionAlgHom_comp (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    (sectionAlgHom g f hf hexact).comp (symAlgMap f) = Ideal.Quotient.mkₐ R (rangeIdeal g) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, AlgHom.comp_apply, symAlgMap_ι,
    sectionAlgHom_ι, phiMap_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact mk_ι_eq g f hexact (Function.rightInverse_surjInv hf (f x))

/-- The kernel of `symAlgMap f` is contained in `I`. -/
theorem ker_symAlgMap_le_rangeIdeal (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g)
    {z : SymmetricAlgebra R M₁} (hz : symAlgMap f z = 0) : z ∈ rangeIdeal g := by
  have h := congrArg (fun φ => φ z) (sectionAlgHom_comp g f hf hexact)
  simp only [AlgHom.comp_apply] at h
  rw [hz, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact h.symm

end

end SymPow

/-! ## Exterior powers

We use Mathlib's `exteriorPower` (notation `⋀[R]^n M`) and `exteriorPower.map`. -/

namespace ExtPow

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

end ExtPow

/-! ## Main statements -/

open SymPow ExtPow

/-! ### Exactness for symmetric powers -/

/-! ### Exterior powers -/

/-- `exteriorPower.map n f`, viewed in the exterior algebra via the coercion, agrees with the
algebra map `ExteriorAlgebra.map f`. -/
theorem ExtPow.map_coe
    {R : Type*} [CommRing R] {M₁ N : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup N] [Module R N] (f : M₁ →ₗ[R] N) (n : ℕ) (x : ⋀[R]^n M₁) :
    ((exteriorPower.map n f x : ExteriorAlgebra R N))
      = ExteriorAlgebra.map f (x : ExteriorAlgebra R M₁) :=
  exteriorPower.coe_map f x

/-! ### The degree map and the section map for exterior algebras

The degree-tracking algebra map `degreeMap : ∧(M₁) → ∧(M₁)[X]`, sending `ι m ↦ C(ι m)·X`, and the
section algebra map `sectionAlgHom : ∧(M) → ∧(M₁)/I`, where `I` is the *two-sided* ideal
generated by `ι(range g)`. -/

namespace ExtPow

open Polynomial

section DegreeMap
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

end DegreeMap

section Ideal
variable {R : Type*} [CommRing R]
variable {M M₁ M₂ : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

end Ideal

section Degree
variable {R : Type*} [CommRing R]
variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

local notation "𝕀" => (LinearMap.range (ExteriorAlgebra.ι R (M := M₁)))

end Degree

end ExtPow

/-! ### Exactness for exterior powers -/

end

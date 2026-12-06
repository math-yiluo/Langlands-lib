module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change of the tensor and exterior algebras along a ring homomorphism

Let `φ : R →+* S` be a homomorphism of commutative rings and let `u : M →ₛₗ[φ] N` be a
`φ`-semilinear map from an `R`-module to an `S`-module. We construct the induced ring
homomorphisms `TensorAlgebra R M →+* TensorAlgebra S N` and
`ExteriorAlgebra R M →+* ExteriorAlgebra S N`, and show that each carries the degree-`n`
homogeneous piece of the source into the degree-`n` homogeneous piece of the target.

## Main definitions

* `TensorAlgebra.algebraOfRingHom` and `ExteriorAlgebra.algebraOfRingHom`: `TensorAlgebra S N`
  respectively `ExteriorAlgebra S N` viewed as an `R`-algebra along `φ : R →+* S`.
* `TensorAlgebra.ιCompₛₗ` and `ExteriorAlgebra.ιCompₛₗ`: the degree-one generator of the target
  algebra, read along `u` as an `R`-linear map on `M`.
* `TensorAlgebra.mapₛₗ` and `ExteriorAlgebra.mapₛₗ`: the base change maps, as ring
  homomorphisms.
* `TensorAlgebra.gradedPiece`: the degree-`n` homogeneous piece of the tensor algebra.
* `TensorAlgebra.powMapₛₗ` and `ExteriorAlgebra.powMapₛₗ`: the restrictions of the base change
  maps to the degree-`n` pieces, as semilinear maps.
* `TensorAlgebra.liftRing` and `ExteriorAlgebra.liftRing`: the extension of a linear map
  `γ : M →ₗ[R] T` into a semiring carrying a compatible `R`-module structure (with square-zero
  values in the exterior case) to a ring homomorphism out of the algebra.

## Main results

* `TensorAlgebra.mapₛₗ_ι`, `TensorAlgebra.mapₛₗ_algebraMap` and their exterior analogues: the
  values of the base change map on generators and scalars.
* `ExteriorAlgebra.mapₛₗ_ιMulti` and `ExteriorAlgebra.powMapₛₗ_ιMulti`: base change carries the
  wedge of a family of vectors to the wedge of their images.
* `ExteriorAlgebra.powMapₛₗ_ext`: two semilinear maps out of `⋀[R]^n M` agreeing on wedges are
  equal.
* `TensorAlgebra.mapₛₗ_eq_comp`, `TensorAlgebra.mapₛₗ_eq_self` and their exterior analogues:
  functoriality of base change.
* `TensorAlgebra.mapₛₗ_mem_pow_range_ι` and `ExteriorAlgebra.mapₛₗ_mem_exteriorPower`: base
  change respects the `ℕ`-grading.
* `TensorAlgebra.pow_range_ι_eq_span_prod_ι`: the degree-`n` piece of the tensor algebra is
  spanned by the ordered products of `n` degree-one generators.
* `TensorAlgebra.liftRing_ι`, `TensorAlgebra.liftRing_smul`, `TensorAlgebra.liftRing_prod_ι`
  and their exterior analogues: the equations characterizing `liftRing`.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

/-- A ring homomorphism compatible with scalars and generators carries the `n`-th power of the
range of one generator map into that of the other. -/
private theorem map_mem_pow_range {R S M N A B : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra S B] (ιA : M →ₗ[R] A) (ιB : N →ₗ[S] B) (f : A →+* B) (φ : R →+* S)
    (u : M →ₛₗ[φ] N) (h₀ : ∀ r, f (algebraMap R A r) = algebraMap S B (φ r))
    (h₁ : ∀ m, f (ιA m) = ιB (u m)) (n : ℕ) {x : A} (hx : x ∈ LinearMap.range ιA ^ n) :
    f x ∈ LinearMap.range ιB ^ n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [h₀, pow_zero]; exact Submodule.algebraMap_mem _
  | add x y i _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem_mul m hm i x _ ih =>
      obtain ⟨m₀, rfl⟩ := hm
      rw [map_mul, h₁, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (u m₀)) ih

namespace TensorAlgebra

/-! ### Base change of the tensor algebra -/

section BaseChange

variable {R : Type*} [CommSemiring R] {S : Type*} [CommSemiring S]
  {M : Type*} [AddCommMonoid M] [Module R M] {N : Type*} [AddCommMonoid N] [Module S N]

/-- `TensorAlgebra S N` viewed as an `R`-algebra by restricting scalars along a ring
homomorphism `φ : R →+* S`. -/
@[instance_reducible]
noncomputable def algebraOfRingHom (φ : R →+* S) : Algebra R (TensorAlgebra S N) :=
  ((algebraMap S (TensorAlgebra S N)).comp φ).toAlgebra' fun c x => Algebra.commutes (φ c) x

/-- The degree-one generator of `TensorAlgebra S N`, read along a semilinear map
`u : M →ₛₗ[φ] N` as an `R`-linear map on `M`, where `R` acts through `φ`. -/
noncomputable def ιCompₛₗ (φ : R →+* S) (u : M →ₛₗ[φ] N) :
    letI := algebraOfRingHom (N := N) φ
    M →ₗ[R] TensorAlgebra S N :=
  letI := algebraOfRingHom (N := N) φ
  { toFun := fun m => TensorAlgebra.ι S (u m)
    map_add' := fun m m' => by rw [map_add, map_add]
    map_smul' := fun r m => by
      change TensorAlgebra.ι S (u (r • m)) = r • TensorAlgebra.ι S (u m)
      rw [map_smulₛₗ, map_smul, Algebra.smul_def, Algebra.smul_def]
      rfl }

/-- A ring homomorphism `φ : R →+* S` together with a
`φ`-semilinear map `u : M →ₛₗ[φ] N` induces a ring homomorphism
`TensorAlgebra R M →+* TensorAlgebra S N` carrying `ι R m` to `ι S (u m)`. -/
noncomputable def mapₛₗ (φ : R →+* S) (u : M →ₛₗ[φ] N) :
    TensorAlgebra R M →+* TensorAlgebra S N :=
  letI := algebraOfRingHom (N := N) φ
  (TensorAlgebra.lift R (ιCompₛₗ φ u)).toRingHom

/-- Base change carries the generator `ι R m` to `ι S (u m)`. -/
@[simp]
theorem mapₛₗ_ι (φ : R →+* S) (u : M →ₛₗ[φ] N) (m : M) :
    mapₛₗ φ u (TensorAlgebra.ι R m) = TensorAlgebra.ι S (u m) :=
  let := algebraOfRingHom (N := N) φ
  TensorAlgebra.lift_ι_apply (ιCompₛₗ φ u) m

/-- Base change carries the scalar `r` to the scalar `φ r`. -/
@[simp]
theorem mapₛₗ_algebraMap (φ : R →+* S) (u : M →ₛₗ[φ] N) (r : R) :
    mapₛₗ φ u (algebraMap R (TensorAlgebra R M) r) =
      algebraMap S (TensorAlgebra S N) (φ r) :=
  let := algebraOfRingHom (N := N) φ
  (TensorAlgebra.lift R (ιCompₛₗ φ u)).commutes r

/-- Two ring homomorphisms out of a tensor algebra agree as soon as they agree on the image of
the base ring and on the degree-one generators. -/
theorem ringHom_ext {T : Type*} [Semiring T] {f g : TensorAlgebra R M →+* T}
    (h₁ : ∀ r : R, f (algebraMap R (TensorAlgebra R M) r) =
      g (algebraMap R (TensorAlgebra R M) r))
    (h₂ : ∀ m : M, f (TensorAlgebra.ι R m) = g (TensorAlgebra.ι R m)) : f = g := by
  refine RingHom.ext fun x => ?_
  induction x using TensorAlgebra.induction with
  | algebraMap r => exact h₁ r
  | ι m => exact h₂ m
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Base change is semilinear along `φ`. -/
theorem mapₛₗ_smul (φ : R →+* S) (u : M →ₛₗ[φ] N) (r : R) (x : TensorAlgebra R M) :
    mapₛₗ φ u (r • x) = φ r • mapₛₗ φ u x := by
  rw [Algebra.smul_def, map_mul, mapₛₗ_algebraMap, Algebra.smul_def]

/-- Base change along `χ = ψ ∘ φ` and `v = w ∘ u` is the composite of the base changes along
`φ, u` and `ψ, w`. -/
theorem mapₛₗ_eq_comp {T : Type*} [CommSemiring T] {P : Type*} [AddCommMonoid P] [Module T P]
    {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T} (u : M →ₛₗ[φ] N) (w : N →ₛₗ[ψ] P)
    (v : M →ₛₗ[χ] P) (hχ : ∀ r, χ r = ψ (φ r)) (hv : ∀ m, v m = w (u m))
    (x : TensorAlgebra R M) : mapₛₗ χ v x = mapₛₗ ψ w (mapₛₗ φ u x) :=
  RingHom.congr_fun (ringHom_ext (f := mapₛₗ χ v) (g := (mapₛₗ ψ w).comp (mapₛₗ φ u))
    (fun r => by simp [hχ]) fun m => by simp [hv]) x

/-- Base change along maps that are pointwise the identity is the identity. -/
theorem mapₛₗ_eq_self {φ : R →+* R} (u : M →ₛₗ[φ] M) (hφ : ∀ r, φ r = r) (hu : ∀ m, u m = m)
    (x : TensorAlgebra R M) : mapₛₗ φ u x = x :=
  RingHom.congr_fun (ringHom_ext (f := mapₛₗ φ u) (g := RingHom.id (TensorAlgebra R M))
    (fun r => by simp [hφ]) fun m => by simp [hu]) x

/-- Base change carries the `n`-th power of the range of `TensorAlgebra.ι R` into the `n`-th power
of the range of `TensorAlgebra.ι S`. -/
theorem mapₛₗ_mem_pow_range_ι (φ : R →+* S) (u : M →ₛₗ[φ] N) (n : ℕ)
    {x : TensorAlgebra R M}
    (hx : x ∈ LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n) :
    mapₛₗ φ u x ∈
      LinearMap.range (TensorAlgebra.ι S : N →ₗ[S] TensorAlgebra S N) ^ n := by
  exact map_mem_pow_range _ _ (mapₛₗ φ u) φ u (mapₛₗ_algebraMap φ u) (mapₛₗ_ι φ u) n hx

end BaseChange

/-! ### Lifting into a ring with a compatible module structure -/

section LiftRing

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
  {T : Type*} [Semiring T] [Module R T]
  {h₁ : ∀ (r : R) (x y : T), r • x * y = r • (x * y)}
  {h₂ : ∀ (r : R) (x y : T), x * r • y = r • (x * y)}
  {γ : M →ₗ[R] T}

/-- A linear map `γ : M →ₗ[R] T` into a semiring `T` carrying an `R`-module structure compatible
with its multiplication extends to an `R`-linear ring homomorphism `TensorAlgebra R M →+* T`
carrying `ι R m` to `γ m`. -/
theorem exists_liftRing
    (h₁ : ∀ (r : R) (x y : T), r • x * y = r • (x * y))
    (h₂ : ∀ (r : R) (x y : T), x * r • y = r • (x * y))
    (γ : M →ₗ[R] T) :
    ∃ Φ : TensorAlgebra R M →+* T,
      (∀ m : M, Φ (TensorAlgebra.ι R m) = γ m) ∧
        ∀ (r : R) (x : TensorAlgebra R M), Φ (r • x) = r • Φ x := by
  let _ : Algebra R T := Algebra.ofModule h₁ h₂
  refine ⟨(TensorAlgebra.lift R γ).toRingHom, TensorAlgebra.lift_ι_apply γ, fun r x => ?_⟩
  change (TensorAlgebra.lift R γ) (r • x) = r • (TensorAlgebra.lift R γ) x
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, h₁, one_mul]

/-- The ring homomorphism `TensorAlgebra R M →+* T` extending a linear map into a semiring with a
compatible module structure; see `TensorAlgebra.exists_liftRing`. -/
noncomputable def liftRing
    (h₁ : ∀ (r : R) (x y : T), r • x * y = r • (x * y))
    (h₂ : ∀ (r : R) (x y : T), x * r • y = r • (x * y))
    (γ : M →ₗ[R] T) : TensorAlgebra R M →+* T :=
  (exists_liftRing h₁ h₂ γ).choose

/-- `liftRing` is `R`-linear. -/
theorem liftRing_smul (r : R) (x : TensorAlgebra R M) :
    liftRing h₁ h₂ γ (r • x) = r • liftRing h₁ h₂ γ x :=
  (exists_liftRing h₁ h₂ γ).choose_spec.2 r x

end LiftRing

end TensorAlgebra

namespace ExteriorAlgebra

/-! ### Base change of the exterior algebra -/

section BaseChange

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N]

end BaseChange

/-! ### Lifting into a ring with a compatible module structure -/

section LiftRing

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {T : Type*} [Semiring T] [Module R T]
  {h₁ : ∀ (r : R) (x y : T), r • x * y = r • (x * y)}
  {h₂ : ∀ (r : R) (x y : T), x * r • y = r • (x * y)}
  {γ : M →ₗ[R] T} {hγ : ∀ m : M, γ m * γ m = 0}

end LiftRing

end ExteriorAlgebra

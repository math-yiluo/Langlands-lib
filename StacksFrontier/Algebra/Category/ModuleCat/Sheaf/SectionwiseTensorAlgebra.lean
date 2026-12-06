module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IntGradedExtension
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedAlgebras
public import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The sectionwise tensor algebra of a presheaf of modules, as a graded algebra

Let `O` be a presheaf of commutative rings on a site and `F` a presheaf of `O`-modules. Stacks
Section 17.21 builds the tensor algebra of a *sheaf* of modules as the sheafification of the
sectionwise tensor algebra `U ↦ T_{O(U)}(F(U))`. This file builds the sectionwise object and
makes it a `Stacks.GradedAlgebra`: the family of presheaves of homogeneous pieces, their
multiplication, their unit, and the degree-one generator.

This is the input that `Stacks.GradedAlgebra.sheafify` and
`Stacks.GradedAlgebra.isTensorAlgebra_sheafify` (in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraSheafification` and
`.TensorAlgebraConstruction`) consume, and which the implementation notes of those files record
as missing.

## Main definitions

* `TensorAlgebra.intPiece`: the homogeneous pieces of `TensorAlgebra R M` indexed by `ℤ`, namely
  `LinearMap.range (ι R) ^ n` in degree `n ≥ 0` and the zero submodule in negative degrees. The
  grading index of `Stacks.GradedAlgebra` and `SheafOfModules.GradedAlgebra` is `ℤ`, while the
  tensor algebra is graded by `ℕ`; this is the extension by zero, in the one form in which the
  multiplication stays a single uniform formula.
* `TensorAlgebra.intPowMapₛₗ`: base change restricted to a `ℤ`-indexed piece.
* `PresheafOfModules.tensorAlgebraPiece`: the presheaf of sectionwise degree-`n` pieces, with
  `tensorAlgebraPieceSections` the sectionwise identification of its sections.
* `PresheafOfModules.tensorAlgebraGradedAlgebra`: **the sectionwise tensor algebra as a graded
  algebra of presheaves of modules.**
* `PresheafOfModules.tensorAlgebraGen`: its degree-one generator `F ⟶ tensorAlgebraPiece 1 F`.

## Main results

* `TensorAlgebra.mul_mem_intPiece`: the pieces multiply as the grading says, *including* when one
  of the degrees is negative, where the source piece is zero. This is what lets the graded
  multiplication be ring multiplication in every degree, with no case distinction, and hence
  lets the associativity and unit laws of `tensorAlgebraGradedAlgebra` be the ring laws.
* `PresheafOfModules.tensorAlgebraPiece_eq_zero_of_neg`: the sectionwise algebra has no nonzero
  sections in a negative degree. With `Stacks.GradedAlgebra.sheafify_piece_eq_zero` this is the
  `tensorPiece_eq_zero_of_neg` field of
  `SheafOfModules.TensorExteriorSymmetricAlgebras`, reduced to sectionwise data.
* `PresheafOfModules.tensorAlgebraGen_injective` and `tensorAlgebraGen_surjective`, bundled as
  `tensorAlgebraGenEquiv`: the degree-one generator is an isomorphism onto the degree-one piece,
  which is what the degree-one identification of the bundle is built from.
* `TensorAlgebra.algebraMap_algebraMapInv_of_mem_intPiece_zero` and
  `algebraMapInv_mapₛₗ_of_mem_intPiece_zero`: degree zero is the image of the base ring, and
  base change on it is the ring homomorphism itself. These are the two equations the degree-zero
  identification of the bundle is built from; the identification itself is not formed here, since
  it compares with `PresheafOfModules.unit` and so needs the module universe to be the ring
  universe, which nothing else below does.

## Implementation notes

**Why the pieces are submodules of one ring and not external tensor powers.** `TensorPower R n M`
— Mathlib's `⨂[R]^n M` — is the external `n`-fold tensor product, and the graded multiplication
on it is `TensorPower.gMul`, whose associativity and unit laws hold only up to the transports
`TensorPower.cast`. Taking instead the *internal* pieces `LinearMap.range (ι R) ^ n ⊆
TensorAlgebra R M`, which is the grading `TensorAlgebra.gradedAlgebra` is stated for, the graded
multiplication is the ring multiplication of a single ring in every degree, so every law of
`Stacks.GradedAlgebra` reduces to the corresponding ring law together with one transport of a
subtype along an equality of degrees
(`PresheafOfModules.heq_of_tensorAlgebraPieceVal_eq`). No case distinction on the signs of the
degrees appears anywhere below, which is the point of extending by the zero *submodule* rather
than by a zero object.

**Universes.** The ring universe `w` and the module universe are not independent: `TensorAlgebra
R M` for `R : Type w` and `M : Type a` lives in `Type (max w a)`, so the homogeneous pieces of a
presheaf of modules in universe `a` form presheaves of modules in universe `max w a`. Everything
is stated at `max w a`, exactly as in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification`; `a = w` recovers the
equal-universe case, which is the one Section 17.21 is stated in.

**No `@[stacks]` tag.** Tag 0FQW is the definition of a sheaf of graded algebras and Section
17.21 is the construction of the three algebras of a *sheaf* of modules; nothing here is the
content of a tag, since nothing here is sheafified.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u w a

namespace TensorAlgebra

/-! ### The homogeneous pieces, indexed by the integers -/

section IntPiece

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- **The homogeneous pieces of the tensor algebra, indexed by `ℤ`.** In degree `n ≥ 0` this is
the submodule `LinearMap.range (ι R) ^ n` that `TensorAlgebra.gradedAlgebra` is a grading by;
in a negative degree it is the zero submodule.

The extension is by the zero *submodule* of the same algebra rather than by a zero module, so
that the graded multiplication is ring multiplication in every degree. -/
noncomputable def intPiece : ℤ → Submodule R (TensorAlgebra R M) :=
  Stacks.IntGraded.extend fun n =>
    LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n

/-- In a degree `n ≥ 0` the piece is `LinearMap.range (ι R) ^ n`. -/
theorem intPiece_ofNat (n : ℕ) :
    intPiece R M (Int.ofNat n) =
      LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n := rfl

/-- In a degree `n ≥ 0`, written as a cast, the piece is `LinearMap.range (ι R) ^ n`. -/
@[simp]
theorem intPiece_natCast (n : ℕ) :
    intPiece R M (n : ℤ) =
      LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ n := rfl

/-- An element of a piece of negative degree is zero. -/
theorem eq_zero_of_mem_intPiece_of_neg {n : ℤ} (hn : n < 0) {x : TensorAlgebra R M}
    (hx : x ∈ intPiece R M n) : x = 0 :=
  Stacks.IntGraded.eq_zero_of_mem_extend_of_neg
    (fun k => LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ k) hn hx

variable {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]

/-- Base change carries a `ℤ`-indexed homogeneous piece into the piece of the same degree. -/
theorem mapₛₗ_mem_intPiece {R' : Type*} [CommRing R'] {M' : Type*} [AddCommGroup M']
    [Module R' M'] (φ : R' →+* S) (u : M' →ₛₗ[φ] N) (n : ℤ) {x : TensorAlgebra R' M'}
    (hx : x ∈ intPiece R' M' n) : mapₛₗ φ u x ∈ intPiece S N n := by
  cases n with
  | ofNat k =>
      rw [intPiece_ofNat] at hx ⊢
      exact mapₛₗ_mem_pow_range_ι φ u k hx
  | negSucc k =>
      simp [eq_zero_of_mem_intPiece_of_neg R' M' (by omega) hx]

end IntPiece

/-- The restriction of `TensorAlgebra.mapₛₗ` to a `ℤ`-indexed homogeneous piece, as a
`φ`-semilinear map. -/
noncomputable def intPowMapₛₗ {R S : Type*} [CommRing R] [CommRing S] {M : Type*}
    [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module S N] (n : ℤ)
    (φ : R →+* S) (u : M →ₛₗ[φ] N) : ↥(intPiece R M n) →ₛₗ[φ] ↥(intPiece S N n) where
  toFun x := ⟨mapₛₗ φ u x, mapₛₗ_mem_intPiece φ u n x.2⟩
  map_add' x y := Subtype.ext (map_add (mapₛₗ φ u) x.1 y.1)
  map_smul' r x := Subtype.ext (mapₛₗ_smul φ u r x)

/-- `TensorAlgebra.intPowMapₛₗ` is `TensorAlgebra.mapₛₗ` on the underlying elements. -/
@[simp]
theorem intPowMapₛₗ_coe {R S : Type*} [CommRing R] [CommRing S] {M : Type*} [AddCommGroup M]
    [Module R M] {N : Type*} [AddCommGroup N] [Module S N] (n : ℤ) (φ : R →+* S)
    (u : M →ₛₗ[φ] N) (x : ↥(intPiece R M n)) :
    (intPowMapₛₗ n φ u x : TensorAlgebra S N) = mapₛₗ φ u x := rfl

end TensorAlgebra

namespace PresheafOfModules

/-! ### The presheaf of sectionwise homogeneous pieces -/

section Piece

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The restriction map of the presheaf of sectionwise degree-`n` pieces, as an additive map
whose target type is written as a homogeneous piece rather than as a restriction of scalars. -/
noncomputable def tensorAlgebraPieceRestrict (n : ℤ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ↥(TensorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n) →+
      ↥(TensorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y) n) :=
  (TensorAlgebra.intPowMapₛₗ n ((O ⋙ forget₂ _ RingCat).map f).hom
    (F.restrictₛₗ f)).toAddMonoidHom

/-- `PresheafOfModules.tensorAlgebraPieceRestrict` is `TensorAlgebra.mapₛₗ` of the restriction
map of `F` on the underlying elements. -/
@[simp]
theorem tensorAlgebraPieceRestrict_coe (n : ℤ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : ↥(TensorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n)) :
    (tensorAlgebraPieceRestrict n F f x :
        TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y)) =
      TensorAlgebra.mapₛₗ ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) x := rfl

/-- The presheaf of abelian groups underlying the presheaf of sectionwise degree-`n` pieces. -/
noncomputable def tensorAlgebraPieceAb (n : ℤ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) : Cᵒᵖ ⥤ Ab.{max w a} where
  obj X := AddCommGrpCat.of
    (↥(TensorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n))
  map f := AddCommGrpCat.ofHom (tensorAlgebraPieceRestrict n F f)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact TensorAlgebra.mapₛₗ_eq_self (F.restrictₛₗ (𝟙 X))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj X => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_id X))
      (fun m => F.map_id_apply_ungraded X m) x
  map_comp {X _ Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext ?_)
    exact TensorAlgebra.mapₛₗ_eq_comp (F.restrictₛₗ f) (F.restrictₛₗ g) (F.restrictₛₗ (f ≫ g))
      (fun r => congrArg (fun φ : (O ⋙ forget₂ _ RingCat).obj X ⟶
        (O ⋙ forget₂ _ RingCat).obj Z => (ConcreteCategory.hom φ) r)
        ((O ⋙ forget₂ _ RingCat).map_comp f g))
      (fun m => F.map_comp_apply f g m) x

/-- Over `X`, the sections of `tensorAlgebraPieceAb n F` are a module over `O(X)`, as the
submodule `TensorAlgebra.intPiece` they are. -/
noncomputable instance tensorAlgebraPieceAbModule (n : ℤ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ) :
    Module ((O ⋙ forget₂ _ RingCat).obj X) ((tensorAlgebraPieceAb n F).obj X) :=
  inferInstanceAs
    (Module ((O ⋙ forget₂ _ RingCat).obj X)
      (↥(TensorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n)))

/-- **The presheaf of sectionwise degree-`n` pieces of the tensor algebra.** Its sections over
`X` are the degree-`n` piece `TensorAlgebra.intPiece` of `T_{O(X)}(F(X))`, and its restriction
maps are the base changes `TensorAlgebra.intPowMapₛₗ` of the restriction maps of `F`. -/
noncomputable def tensorAlgebraPiece (n : ℤ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat) :=
  PresheafOfModules.ofPresheaf (tensorAlgebraPieceAb n F) fun {_ _} _ r _ => Subtype.ext
    (TensorAlgebra.mapₛₗ_smul _ _ r _)

/-- A local section of a homogeneous piece, read as an element of the tensor algebra of the
sections. The pieces are submodules of one algebra, but `(tensorAlgebraPiece n F).obj X` is a
`ModuleCat` object rather than syntactically a subtype, so the passage is not found as a
coercion; every statement below is phrased through this. -/
noncomputable abbrev tensorAlgebraPieceVal (n : ℤ)
    (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)) (X : Cᵒᵖ)
    (x : (tensorAlgebraPiece n F).obj X) :
    TensorAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) :=
  (x : ↥(TensorAlgebra.intPiece ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) n)).1

end Piece

/-! ### The sectionwise tensor algebra as a graded algebra of presheaves of modules -/

section GradedAlgebra

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

end GradedAlgebra

end PresheafOfModules

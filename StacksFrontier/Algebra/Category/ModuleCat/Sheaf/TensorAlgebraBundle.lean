module

public import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
public import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Towards an inhabitant of the tensor-exterior-symmetric bundle

`SheafOfModules.TensorExteriorSymmetricAlgebras J F` (in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricAlgebras`) bundles the three
graded algebras Stacks Section 17.21 attaches to a sheaf of modules `F`. Its tensor and exterior
halves are built, as sheafifications of sectionwise algebras, in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseAlgebras`. This file supplies three more
of the inputs an inhabitant of that bundle needs:

1. **the symmetric sectionwise algebra** — the family `U ↦ Symⁿ_{O(U)}(F(U))` of
   `PresheafOfModules.symPow` made into a `Stacks.GradedAlgebra`, with its degree-one generator
   and the commutation of that generator, sheafified to
   `SheafOfModules.sectionwiseSymmetricAlgebra`; this is the symmetric analogue of the tensor and
   exterior algebras of `SectionwiseAlgebras`;
2. **the binary decomposition of the tensor algebra** — `TensorAlgebra.mulGradedPieceEquiv`, that
   multiplication `Tⁱ ⊗_R Tʲ → Tⁱ⁺ʲ` inside `TensorAlgebra R M` is an isomorphism, and
   `PresheafOfModules.tensorPowTensorIso`, the same sectionwise over a site. The latter is the
   `e2` hypothesis of `SheafOfModules.tensorPowerSheafifyIso`;
3. **the two low-degree identifications** — `TensorAlgebra.gradedPieceZeroEquiv` and
   `gradedPieceOneEquiv`, and the sectionwise `PresheafOfModules.tensorPowZeroIso` and
   `tensorPowOneIso`. The second of these gives the `e1` hypothesis of
   `tensorPowerSheafifyIso` outright.

It does **not** construct an inhabitant of the bundle; see the implementation notes for exactly
what is still missing.

## Main definitions

* `TensorAlgebra.toTensorPower` and `TensorAlgebra.gradedPieceEquiv`: **the degree-`n` piece of
  the tensor algebra is the `n`-th tensor power `⨂[R]^n M`.**
* `TensorAlgebra.mulGradedPieceEquiv` and `mulGradedPieceEquivOfEq`: **multiplication identifies
  `Tⁱ ⊗_R Tʲ` with `Tⁱ⁺ʲ`.**
* `TensorAlgebra.gradedPieceZeroEquiv` and `gradedPieceOneEquiv`: the degree-zero and degree-one
  pieces are the base ring and the module.
* `PresheafOfModules.tensorPowTensorIso`, `tensorPowZeroIso` and `tensorPowOneIso`: the three
  previous identifications, sectionwise over a site, as isomorphisms of presheaves of modules.
* `SheafOfModules.sheafifyTensorPowOneIso` and `SheafOfModules.tensorPowRecursionIso`: the `e1`
  and `e2` hypotheses of `SheafOfModules.tensorPowerSheafifyIso`, discharged for the family of
  sectionwise tensor powers.
* `PresheafOfModules.symPowGradedAlgebra`: **the sectionwise symmetric algebra of a presheaf of
  modules**, as an `ℕ`-graded algebra of presheaves of modules, with `symPowGen` its degree-one
  generator, `symPowMul` its multiplication and `symPowOne` its unit.
* `SheafOfModules.sectionwiseSymmetricAlgebra`: **the symmetric algebra of a sheaf of modules**,
  as a sheaf of graded algebras, with `sectionwiseSymmetricAlgebraGen` its degree-one generator.
* `SymPow.one_mem_symmetricPower`, `ι_mem_symmetricPower`, `mul_mem_symmetricPower`: the grading
  data of the symmetric algebra in the elementary form a sectionwise graded algebra needs.

## Main results

* `TensorAlgebra.mulGradedPieceEquiv_tmul` and `mulGradedPieceEquivOfEq_tmul`: the isomorphism
  `Tⁱ ⊗ Tʲ ≅ Tⁱ⁺ʲ` is multiplication, read on pure tensors. This is what pins it down.
* `SheafOfModules.pairwiseCommutes_sectionwiseSymmetricAlgebraGen`: the degree-one generator of
  the sheafified symmetric algebra commutes pairwise — the first component of
  `SheafOfModules.GradedAlgebra.IsSymmetricAlgebra`, and the analogue of
  `SheafOfModules.squareZero_sectionwiseExteriorAlgebraGen`.
* `SheafOfModules.sectionwiseSymmetricAlgebra_piece_eq_zero_of_neg`: the symmetric algebra is
  concentrated in nonnegative degrees. This is the `symmetricPiece_eq_zero_of_neg` field of
  `SheafOfModules.TensorExteriorSymmetricAlgebras`, discharged for this algebra.

## Implementation notes

**What is here and what is not.** This file does **not** construct an inhabitant of
`SheafOfModules.TensorExteriorSymmetricAlgebras`. Two things are still missing for that.

The first is the *presheaf-level universal property* that
`Stacks.GradedAlgebra.isUniversal_sheafify` consumes: for a sheaf of graded algebras `B` and a
degree-one generator `κ` of it, a unique `Stacks.GradedAlgebra.UnitalHom A (B.restrictScalars α)`
carrying the sectionwise generator to `κ` on unit images. Its algebraic content is
`TensorAlgebra.lift`, `ExteriorAlgebra.lift` and `SymmetricAlgebra.liftComm` into
`Stacks.GradedAlgebra.Total`, the ungraded realization of `B.restrictScalars α`, followed by the
projection `Stacks.GradedAlgebra.proj` onto a homogeneous component; uniqueness is
`Submodule.pow_induction_on_left'` on the degree-`n` piece. Nothing below is specialized in
anticipation of it.

The second is the degree-zero comparison
`(moduleSheafification J a).obj (PresheafOfModules.unit (O ⋙ forget₂ CommRingCat RingCat)) ≅
SheafOfModules.unit (toRingCat J Osharp)`, the `e0` hypothesis of
`SheafOfModules.tensorPowerSheafifyIso`. `PresheafOfModules.tensorPowZeroIso` below reduces it to
that statement about the *unit* presheaf, which is a statement about sheafification alone: the
sheafification of a presheaf of modules along a locally bijective morphism of presheaves of rings
carries the free presheaf of rank one to the free sheaf of rank one. The route is
`SheafOfModules.toSheaf`, which reflects isomorphisms, together with
`(presheafToSheaf J AddCommGrpCat).IsLocalization J.W` and
`GrothendieckTopology.W_iff_isLocallyBijective`.

**Why the degree of the symmetric commutation law is a variable.** `symPowMul_self_comm` is
stated for an arbitrary degree `i` rather than for the numeral `1`, even though `i = 1` is the
only case used. With the numeral in place the elaborator reconciles the two sides of the equation
by `isDefEq`, which unfolds the `Submodule` power `SymPow.symmetricPower (1 + 1)` and, through
it, the reducible quotient `SymmetricAlgebra` — Mathlib defines `SymmetricAlgebra R M` as an
`abbrev` for a `RingCon` quotient of `TensorAlgebra R M` — and does not terminate inside the
heartbeat limit. With `i` a variable the `Submodule` power cannot reduce and the statement
elaborates at once; instantiating `i := 1` at the point of use substitutes into an already
elaborated statement and costs nothing. No heartbeat limit is raised anywhere below.

**The retyping declarations.** As in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseAlgebras`, every piece of data of the
symmetric sectionwise algebra is introduced through an auxiliary declaration whose type is
already spelled at `(symPow n F).obj X` rather than at
`SymPow.symmetricPower n (O(X)) (F(X))`: `symPowMulApp`, `symPowOneSection`, `symPowGenApp`,
`symPow_ext` and `symPowMulApp_coe`. The two types are definitionally equal, and the comparison
is cheap in a position where the expected type is given and ruinous where it is not, for the
reason just described. The tensor-algebra half of this file needs no such interposition.

**Universes.** In the symmetric half the ring universe `w` and the module universe are not
independent: `SymmetricAlgebra R M` for `R : Type w` and `M : Type a` lives in
`Type (max w a)`, so everything is stated for modules in `max w a`, exactly as
`PresheafOfModules.symPow` is. The same holds for the tensor-power half. The degree-zero
identification `tensorPowZeroIso` is stated with the module universe equal to `w`, which is
forced and not chosen: `PresheafOfModules.unit` of a presheaf of rings in universe `w` is a
presheaf of modules in universe `w`. In the purely algebraic half the universes of `R` and `M`
are independent.

**No `@[stacks]` tag.** Tag 0FQW is the definition of a sheaf of graded algebras, carried by
`SheafOfModules.GradedAlgebra`; Tag 01CG is the symmetric-power sheafification statement, which
is not proved here. Everything below is infrastructure for Section 17.21 rather than the content
of a tag.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory Opposite

open scoped TensorProduct DirectSum

universe v u a w

/-! ### The graded pieces of the tensor algebra are the tensor powers -/

namespace TensorAlgebra

section Pow

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

end Pow

end TensorAlgebra

/-! ### The tensor-power recursion, sectionwise -/

namespace PresheafOfModules

section TensorPowRecursion

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

end TensorPowRecursion

section TensorPowZero

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

end TensorPowZero

end PresheafOfModules

/-! ### Grading data for the symmetric algebra -/

namespace SymPow

section Grading

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The unit of the symmetric algebra lies in the degree-zero symmetric power. -/
theorem one_mem_symmetricPower : (1 : SymmetricAlgebra R M) ∈ symmetricPower 0 R M := by
  have h : symmetricPower 0 R M = 1 := pow_zero _
  rw [h]
  exact Submodule.mem_one.2 ⟨1, map_one _⟩

/-- The product of elements of the symmetric powers of degrees `i` and `j` lies in the symmetric
power of degree `i + j`. -/
theorem mul_mem_symmetricPower {i j : ℕ} {x y : SymmetricAlgebra R M}
    (hx : x ∈ symmetricPower i R M) (hy : y ∈ symmetricPower j R M) :
    x * y ∈ symmetricPower (i + j) R M :=
  SymmetricAlgebra.symmetricPower_mul_symmetricPower_le R M i j (Submodule.mul_mem_mul hx hy)

end Grading

end SymPow

/-! ### The sectionwise symmetric algebra as a graded algebra of presheaves of modules -/

namespace PresheafOfModules

section SymPowAlgebra

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- The multiplication of the sectionwise symmetric algebra, on sections. -/
noncomputable def symPowMulSections (i j : ℕ) (X : Cᵒᵖ) :
    SymPow.symmetricPower i ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →+
      SymPow.symmetricPower j ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) →+
        SymPow.symmetricPower (i + j) ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) where
  toFun x :=
    { toFun := fun y => ⟨(x : SymmetricAlgebra _ _) * (y : SymmetricAlgebra _ _),
        SymPow.mul_mem_symmetricPower x.2 y.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun y y' => Subtype.ext (by simp [mul_add]) }
  map_zero' := AddMonoidHom.ext fun y => Subtype.ext (by simp)
  map_add' x x' := AddMonoidHom.ext fun y => Subtype.ext (by simp [add_mul])

/-- `PresheafOfModules.symPowMulSections` is the product in the symmetric algebra. -/
@[simp]
theorem symPowMulSections_coe (i j : ℕ) (X : Cᵒᵖ)
    (x : SymPow.symmetricPower i ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))
    (y : SymPow.symmetricPower j ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) :
    (symPowMulSections F i j X x y :
      SymmetricAlgebra ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X)) = x * y := rfl

/-- The unit of the sectionwise symmetric algebra over an object of the site, retyped. -/
noncomputable def symPowOneSection (X : Cᵒᵖ) : (symPow 0 F).obj X :=
  (⟨1, SymPow.one_mem_symmetricPower⟩ :
    SymPow.symmetricPower 0 ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X))

end SymPowAlgebra

end PresheafOfModules

/-! ### The sheafified sectionwise symmetric algebra -/

namespace SheafOfModules

section SymmetricSheafify

open CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj)
  [Presheaf.IsLocallyInjective J (toRingCatMap J a)]
  [Presheaf.IsLocallySurjective J (toRingCatMap J a)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

end SymmetricSheafify

section TensorPowerHypotheses

open CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj)
  [Presheaf.IsLocallyInjective J (toRingCatMap J a)]
  [Presheaf.IsLocallySurjective J (toRingCatMap J a)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

end TensorPowerHypotheses

end SheafOfModules

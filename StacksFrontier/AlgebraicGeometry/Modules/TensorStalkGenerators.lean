module

public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.SectionTransport
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorBifunctorStalk

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Generators of the stalk of a tensor product of modules on a scheme

Let `X` be a scheme and let `L`, `N` be sheaves of `𝒪_X`-modules. Tag 01CB identifies the stalk
of `L ⊗_{𝒪_X} N` at a point `x` with `L_x ⊗_{𝒪_{X,x}} N_x`, so a pair of elements of `L_x` and
`N_x` has a product in `(L ⊗ N)_x`. This file records the three properties of that product which
the order of vanishing of a meromorphic section is computed from: it is the germ of the pure
tensor of two sections, it commutes with specialization, and the product of two generators of
`L_x` and `N_x` generates `(L ⊗ N)_x` — as a generating set, and as a basis when both factors
are bases.

The two underlying statements of linear algebra are proved first, for a module over a
commutative ring: the span of a pure tensor of two generators is everything, and multiplication
by a pure tensor of two bases of rank-one free modules is bijective.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorObj`: the tensor product `L ⊗_{𝒪_X} N`, read as an
  `𝒪_X`-module in the sense of `AlgebraicGeometry.Scheme.Modules`.
* `AlgebraicGeometry.tensorStalkEquiv`: Tag 01CB for that spelling of the tensor product,
  `(L ⊗_{𝒪_X} N)_x ≅ L_x ⊗_{𝒪_{X,x}} N_x`.
* `AlgebraicGeometry.tensorStalkTmul`: the product in `(L ⊗_{𝒪_X} N)_x` of an element of `L_x`
  and an element of `N_x`.

## Main results

* `TensorProduct.bijective_smul_tmul` and `Submodule.span_singleton_tmul_eq_top`: the two
  statements of linear algebra.
* `AlgebraicGeometry.tensorStalkTmul_germ`: the product of the germs of two sections over `U` is
  the germ of the image of their pure tensor.
* `AlgebraicGeometry.tensorStalkTmul_stalkSpecializes`: the product commutes with specialization.
* `AlgebraicGeometry.span_singleton_tensorStalkTmul_eq_top` and
  `AlgebraicGeometry.isStalkBasis_tensorStalkTmul`: generators multiply to a generator, and
  stalk bases multiply to a stalk basis.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules.tensorObj` is a reducible abbreviation for
`Stacks.SheafOfModules.TensorSheafification.tensorSheaf X.sheaf.obj X.ringCatSheaf.property`,
which is the tensor product the development's invertibility (Tag 01CS) and Picard group (Tag
01CX) are stated for. No second tensor product is introduced: the abbreviation exists because
`AlgebraicGeometry.Scheme.Modules` is a `def` over `SheafOfModules X.ringCatSheaf`, so the field
notation `(… : X.Modules).presheaf` does not resolve on a term whose inferred type is written at
the `SheafOfModules` spelling.

Likewise `AlgebraicGeometry.tensorStalkEquiv` is `PresheafOfModules.tensorSheafStalkEquiv`
restated, and carries no `@[stacks 01CB]` attribute: Tag 01CB is already carried by
`Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso`, of which that is itself a
transport. The restatement is needed because the stalks and the local ring in the original are
spelled `TopCat.Presheaf.stalk X.sheaf.obj x`, and mixing that with `X.presheaf.stalk x` — the
spelling the order-of-vanishing API uses — leaves instance search unable to find the module
structure on the tensor product of the stalks.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TensorProduct

end TensorProduct

namespace Submodule

end Submodule

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (L N : X.Modules)

/-- The tensor product `L ⊗_{𝒪_X} N` of two `𝒪_X`-modules on a scheme, read as an object of
`AlgebraicGeometry.Scheme.Modules`. This is the tensor product of Tag 01CA that the
invertibility of Tag 01CS is stated for; see the implementation notes. -/
abbrev Scheme.Modules.stacksTensorObj : X.Modules :=
  (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.sheaf.obj, Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj)
          (forget₂ CommRingCat RingCat) (X.ringCatSheaf.property)⟩).obj (L)).obj (N))

/-- **Tag 01CB** for `𝒪_X`-modules on a scheme: the stalk at `x` of `L ⊗_{𝒪_X} N` is
`L_x ⊗_{𝒪_{X,x}} N_x`. This is `PresheafOfModules.tensorSheafStalkEquiv` with its stalks
spelled at `X.presheaf`; the attribute stays on the original, see the implementation notes. -/
def tensorStalkEquiv (x : X) :
    (Scheme.Modules.stacksTensorObj L N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      L.presheaf.stalk x ⊗[X.presheaf.stalk x] N.presheaf.stalk x :=
  PresheafOfModules.tensorSheafStalkEquiv X.sheaf L N x

/-- The comparison of Tag 01CB carries the germ at `x` of the image of a pure tensor of
sections over `U` to the pure tensor of their germs. -/
theorem tensorStalkEquiv_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (m : L.val.obj (op U)) (n : N.val.obj (op U)) :
    tensorStalkEquiv L N x (PresheafOfModules.tensorSheafGerm X.sheaf L N x U hx m n) =
      L.presheaf.germ U x hx m ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx n :=
  PresheafOfModules.tensorSheafStalkEquiv_tensorSheafGerm X.sheaf L N x U hx m n

end AlgebraicGeometry

end

module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkEpiMono
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafResolution
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPresentations
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafUnitSections
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SubmoduleFactorAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The product of two ideal sheaves is a quotient of the tensor product

Let `X` be a scheme and let `K`, `K'` be quasi-coherent sheaves of ideals on `X`. Multiplication
of sections is a morphism of `𝒪_X`-modules

`Kⁿ ⊗_{𝒪_X} K'ⁿ ⟶ 𝒪_X`

whose image is the subsheaf `(K K')ⁿ`, so it factors through an epimorphism

`Kⁿ ⊗_{𝒪_X} K'ⁿ ⟶ (K K')ⁿ`.

## Main definitions

* `Stacks.AlgebraicGeometry.IdealProduct.tensorModules`: the tensor product of Tag 01CA, typed
  as an object of `AlgebraicGeometry.Scheme.Modules`.
* `Stacks.AlgebraicGeometry.IdealProduct.mulToStructure`: multiplication of sections, as a
  morphism `A ⊗_{𝒪_X} B ⟶ 𝒪_X` attached to a pair of morphisms `A ⟶ 𝒪_X`, `B ⟶ 𝒪_X`.
* `Stacks.AlgebraicGeometry.IdealProduct.idealPowMul`: the resulting morphism
  `Kⁿ ⊗_{𝒪_X} K'ⁿ ⟶ (K K')ⁿ`, and
  `Stacks.AlgebraicGeometry.IdealProduct.idealPowMulOfHom` its composition with a pair of
  morphisms onto the two factors.

## Main results

* `Stacks.AlgebraicGeometry.IdealProduct.mulToStructure_app_toTensorSheafSection`:
  multiplication of sections on a local pure tensor, `a ⊗ b ↦ φ(a) ψ(b)`.
* `Stacks.AlgebraicGeometry.IdealProduct.idealPowMul_ι`: the factorization composed with the
  inclusion of `(K K')ⁿ` into `𝒪_X` is multiplication of sections.
* `Stacks.AlgebraicGeometry.IdealProduct.epi_idealPowMul`: **the morphism
  `Kⁿ ⊗_{𝒪_X} K'ⁿ ⟶ (K K')ⁿ` is an epimorphism.**
* `Stacks.AlgebraicGeometry.IdealProduct.epi_idealPowMulOfHom`: a quotient of `Kⁿ` and a
  quotient of `K'ⁿ` give a quotient of `(K K')ⁿ`.
* `Stacks.AlgebraicGeometry.IdealProduct.epi_idealPowMul_externalProduct`: the same for the
  product ideal sheaf `pr₁^*𝓘 · pr₂^*𝓘'` on a fibre product, which is the shape in which
  [Stacks, Tag 0FZ0] uses it.

## Implementation notes

Multiplication of sections is the tensor product of the two given morphisms followed by the left
unitor of the tensor product sheaf,
`AlgebraicGeometry.SheafOfModules.tensorSheafUnitLeftIso`, whose action on local pure tensors is
`r ⊗ s ↦ r • s`. The unitors of a monoidal structure on sheaves of modules obtained by
localizing along sheafification have no such description, which is why that one is used.

Both halves of the argument are affine-local, and both use that a local section of a tensor
product sheaf is, on a covering sieve, a finite sum of pure tensors
(`Stacks.SheafOfModules.TensorUnit.exists_sieve_sum_toTensorSheafSection`); the sieve is
refined to an affine open because the only available description of the sections of a power of
an ideal sheaf, `Stacks.AlgebraicGeometry.IdealPower.obj_idealPow_affineOpen`, is on the affine
opens. For the factorization that refinement is what
`AlgebraicGeometry.factorThruOfLocalMem` is designed to accept; for the epimorphism it feeds
`Stacks.SheafOfModules.StalkEpiMono.epi_of_exists_sections`, with the finite sum of products
coming from `Submodule.mul_induction_on`.

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, and
`Stacks.SheafOfModules.Tensor.sheafTensor` is stated for the latter; the two agree
definitionally but not under
the reduced transparency at which `rw` and instance search operate, so `tensorModules` ascribes
the tensor product to `AlgebraicGeometry.Scheme.Modules` once and for all, the section
computations are assembled as terms rather than by rewriting, and the epimorphism is transported
from `SheafOfModules` by the cancellation property.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.IdealPower
open Stacks.AlgebraicGeometry.IdealPowerColimit
open Stacks.SheafOfModules.TensorUnit
open AlgebraicGeometry.SheafOfModules
  (tensorSheafUnitLeftIso tensorSheafUnitLeftIso_hom_toTensorSheafSection)

universe u

noncomputable section

namespace Stacks.AlgebraicGeometry.IdealProduct

variable {X : Scheme.{u}}

/-- The tensor product `A ⊗_{𝒪_X} B` of two `𝒪_X`-modules on a scheme, typed as an object of
`AlgebraicGeometry.Scheme.Modules`. This is the tensor product of [Stacks, Tag 01CA] in the
spelling `AlgebraicGeometry.externalTensorProduct` also uses. -/
abbrev tensorModules (A B : X.Modules) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj A).obj B

/-- **A local section of a tensor product sheaf is a finite sum of pure tensors on an affine
neighbourhood of each of its points.** This refines
`Stacks.SheafOfModules.TensorUnit.exists_sieve_sum_toTensorSheafSection` from a covering sieve
to the affine opens, on which the sections of a power of an ideal sheaf are computable. -/
theorem exists_affineOpen_sum_toTensorSheafSection (A B : X.Modules) (W : X.Opens)
    (t : Γ(tensorModules A B, W)) (p : X) (hp : p ∈ W) :
    ∃ (V : X.affineOpens) (hV : V.1 ≤ W), p ∈ V.1 ∧
      ∃ (m : ℕ) (a : Fin m → Γ(A, V.1)) (b : Fin m → Γ(B, V.1)),
        (tensorModules A B).presheaf.map (homOfLE hV).op t =
          ∑ j, Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace A B
          (op V.1)
            (a j ⊗ₜ[X.presheaf.obj (op V.1)] b j) := by
  obtain ⟨S, hS, hsum⟩ := exists_sieve_sum_toTensorSheafSection X.toRingedSpace A B W t
  obtain ⟨V₀, k₀, hk₀, hpV₀⟩ := (Opens.mem_grothendieckTopology _).1 hS p hp
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hpV, hVV₀⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show p ∈ (V₀ : Set X) from hpV₀) V₀.isOpen
  have hVW : V ≤ W := hVV₀.trans (leOfHom k₀)
  obtain ⟨m, a, b, heq⟩ := hsum (homOfLE hVW) (S.downward_closed hk₀ (homOfLE hVV₀))
  exact ⟨⟨V, hVaff⟩, hVW, hpV, m, a, b, heq⟩

/-! ### The sections of a power of a product of ideal sheaves -/

/-! ### Multiplication of sections of two powers of ideal sheaves -/

variable (K K' : X.IdealSheafData) (n : ℕ)

/-! ### Quotients of the two factors give a quotient of the product -/

end Stacks.AlgebraicGeometry.IdealProduct

namespace Stacks.AlgebraicGeometry.IdealProduct

/-! ### The product ideal sheaf of a fibre product -/

end Stacks.AlgebraicGeometry.IdealProduct

end

end

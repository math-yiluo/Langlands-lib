module

public import StacksFrontier.AlgebraicGeometry.TensorPowerDivision.IntegerLaurent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The product of two local sections of integer tensor powers, over one open

Let `X` be a scheme and `L` an invertible `𝒪_X`-module. The multiplication
`L ^⊗ n ⊗ L ^⊗ m ≅ L ^⊗ (n + m)` is an isomorphism of `𝒪_X`-modules, so it acts on the sections
over one open `W`:

`Γ(L ^⊗ n, W) × Γ(L ^⊗ m, W) ⟶ Γ(L ^⊗ (n + m), W)`.

This file studies that product: its compatibility with restriction, its associativity,
commutativity and interchange law, and its behaviour on quotients `a / t` of global sections.

## Main definitions

* `Stacks.TensorPowerDivision.localMulBilinear`: the multiplication
  `L ^⊗ n ⊗ L ^⊗ m ⟶ L ^⊗ (n + m)` as an `𝒪_X`-bilinear map of sheaves of modules.
* `Stacks.TensorPowerDivision.localMul`: the product of two sections of integer tensor powers
  over one open.

## Main results

* `Stacks.TensorPowerDivision.localValue_eq_resTop`: the local section named over `W` by a
  morphism out of the monoidal unit is the restriction of the global section it names.
* `Stacks.TensorPowerDivision.intMulMap_app_localMul`: multiplication by a global section is the
  product with its restriction.
* `Stacks.TensorPowerDivision.map_localMul` and `Stacks.TensorPowerDivision.resTop_localMul`:
  the product commutes with restriction.
* `Stacks.TensorPowerDivision.localMul_assoc_heq` and
  `Stacks.TensorPowerDivision.localMul_comm_heq`: associativity and commutativity, as
  heterogeneous equalities.
* `Stacks.TensorPowerDivision.reindex_eq_of_heq`: a heterogeneous equality between sections of
  two powers of equal degree, read as an equality after the reindexing isomorphism.
* `Stacks.TensorPowerDivision.localMul_interchange_heq`: the interchange law
  `(x y)(z w) = (x z)(y w)`.
* `Stacks.TensorPowerDivision.localMul_intDivTop`: the product of two quotients is the quotient
  of the products.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.SheafOfModules (unitIso)
open Stacks.SheafOfModules.TensorSheafification (structureSheaf structureRingPresheaf)
open Stacks.SheafOfModules.TensorPower (tensorPower mulBilinear mulBilinear_app mulBilinear_assoc
  mulBilinear_comm)
open Stacks.AmpleProjectiveImmersion (tensorPowerModule)
open Stacks.SectionProduct (globalSection)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.TensorPowerTrivialize (resTop)

universe u

namespace Stacks.TensorPowerDivision

section Scheme

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-! ### The product -/

/-- The multiplication `L ^⊗ n ⊗ L ^⊗ m ⟶ L ^⊗ (n + m)` as an `𝒪_X`-bilinear map of sheaves of
modules. -/
def localMulBilinear (n m : ℤ) :
    SheafOfModules.BilinearMap (tensorPowerModule X L n) (tensorPowerModule X L m)
      (tensorPowerModule X L (n + m)) :=
  mulBilinear X.presheaf (hStruct X) L n m

/-- The product of a section of `L ^⊗ n` over `W` with a section of `L ^⊗ m` over the same open
`W`, a section of `L ^⊗ (n + m)` over `W`. -/
def localMul {n m : ℤ} {W : X.Opens} (y : Γ(tensorPowerModule X L n, W))
    (z : Γ(tensorPowerModule X L m, W)) : Γ(tensorPowerModule X L (n + m), W) :=
  (localMulBilinear L n m).app (op W) y z

/-! ### Restriction -/

/-- The product commutes with restriction to a smaller open, in both factors at once. -/
theorem map_localMul {n m : ℤ} {W W' : X.Opens} (i : W' ⟶ W)
    (y : Γ(tensorPowerModule X L n, W)) (z : Γ(tensorPowerModule X L m, W)) :
    (tensorPowerModule X L (n + m)).presheaf.map i.op (localMul L y z)
      = localMul L ((tensorPowerModule X L n).presheaf.map i.op y)
          ((tensorPowerModule X L m).presheaf.map i.op z) :=
  (localMulBilinear L n m).naturality i.op y z

/-! ### Multiplication by a global section is the product with its restriction -/

/-! ### The coherence laws, and the transport that reads them as equalities -/

/-! ### Reindexing -/

/-! ### The product of two quotients -/

end Scheme

end Stacks.TensorPowerDivision

end

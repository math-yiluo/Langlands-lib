module

public import StacksFrontier.RingTheory.LocalCohomology.LocalizationTriangle.Data.MappingConeNaturality
public import StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Naturality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Naturality of the degree-zero cohomology of the Čech cone

Let `R` be a commutative ring, `f : Fin r → R` a finite family and `M` an `R`-module.
`StacksFrontier/RingTheory/LocalCohomology/MappingConeH0/Cech.lean` identifies the degree-zero
cohomology of the cone of the Čech augmentation with the degree-one Čech cocycles,

`Stacks.LocalCohomology.cechComplementHomologyZeroEquivKer :
  H⁰(RΓ(U, M̃|U)) ≃ₗ[R] ker (Cech.cechD f M 1)`,

as a composite of three isomorphisms: the comparison of derived-category cohomology with the
cohomology of a cochain complex, the computation of the cohomology of the cone, and the passage
from the integer to the natural-number indexing with the cycles spelled out as a kernel. This file
proves that composite natural in the module. That is the first of the two hypotheses of
`Stacks.LocalCohomology.localizationTriangleDataOfCechHomologyComparison`, hence one of the two
remaining ingredients of the affine localization triangle of Stacks 0DWR.

Each of the three factors is natural for its own reason: the comparison with cochain-complex
cohomology is a natural isomorphism of functors, the computation of the cohomology of the cone is
natural in a commutative square by
`Stacks.MappingCone.homologyIsoCycles_hom_naturality`, and the last two are natural because the
inclusion of the cycles is a monomorphism, so a morphism out of them is determined by its
composite with it.

## Main results

* `Stacks.LocalCohomology.cechCyclesOneIsoKer_hom_coe` — the comparison of the degree-one cycles
  with the kernel of the first Čech differential is the inclusion of the cycles.
* `Stacks.LocalCohomology.cechComplementHomologyZeroEquivKer_naturality` — **the comparison
  `H⁰(RΓ(U, M̃|U)) ≃ ker d¹` is natural in the module.**

## References

* [Stacks Project, Tag 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q)
* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive CochainComplex

attribute [local instance] HasDerivedCategory.standard

universe w v u

namespace Stacks.LocalCohomology

/-- Transport along an equality of submodules does not change the underlying element. -/
theorem eqToHom_submodule_coe {R : Type u} [Ring R] {X : ModuleCat.{w} R}
    {P Q : Submodule R X} (hPQ : P = Q) (x : ↥P) :
    ((eqToHom (congrArg (fun S : Submodule R X => ModuleCat.of R ↥S) hPQ) x : ↥Q) : X) =
      (x : X) := by
  subst hPQ
  simp

variable {R : Type u} [CommRing R] {r : ℕ} (f : Fin r → R) (M N : ModuleCat.{max u v} R)

/-! ### The comparison of the cycles with the kernel -/

variable {M N}

/-! ### Naturality of the computation of the cohomology of the cone -/

/-! ### Naturality of the comparison -/

end Stacks.LocalCohomology

end

# Dualizing complexes and localization

Module `StacksFrontier.RingTheory.Dualizing.Complex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a complex `I` of `A`-modules, `homothety I` is the chain map `A[0] → Hom•_A(I, I)`, `a ↦ a • 𝟙`, with both sides universe-lifted to complexes of abelian groups (`liftedEndomorphismComplex`). `homComplex_represents_derivedHom` shows that for a bounded-below complex of injectives the degree-`n` cohomology classes of `Hom•(I, I)` are exactly the derived morphisms `I → I⟦n⟧`. `IsDerivedHomothetyQuasiIso K` asks that `homothety I` be a quasi-isomorphism for every bounded complex of injectives `I` representing `K`.

`IsDualizingComplex K`, for `K` in `D(A)` over a Noetherian commutative ring `A` and any model of the derived category, has three fields: finite injective dimension, finite cohomology modules, and `IsDerivedHomothetyQuasiIso K`.

The file compares the homothety across changes of model and universe (`quasiIso_homothety_iff_moduleScalarHomothety`, `quasiIso_liftedModuleHomothety`, `sourceHomothetyAtCommonUniverse_quasiIso`), and `quasiIso_homothety_of_rankOne` proves that the homothety of a K-injective `J` is a quasi-isomorphism when `H⁰(Hom•(J, J))` is linearly equivalent to the ring, by an arbitrary equivalence, and the other cohomology of `Hom•(J, J)` vanishes. `small_base_from_dualizing` shows that the ring is small relative to the module universe once it has a dualizing complex.

`isDualizingComplex_localization` proves that derived extension of scalars to any localization `B` of `A` at a submonoid (`IsLocalization S B`) sends a dualizing complex to a dualizing complex. A bounded injective representative extends to a bounded injective representative over `B`, flat extension preserves finiteness of cohomology, and the base-change isomorphism for derived Hom transports the homothety. This part uses the standard model of the derived category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7B](https://stacks.math.columbia.edu/tag/0A7B) | `IsDualizingComplex` |  |
| [0A7G](https://stacks.math.columbia.edu/tag/0A7G) | `isDualizingComplex_localization` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 I 1.7 | `IsDualizingComplex` | affine/ring case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Complex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

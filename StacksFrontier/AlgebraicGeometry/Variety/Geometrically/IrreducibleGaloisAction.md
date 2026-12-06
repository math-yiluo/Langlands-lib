# The Galois action on geometric irreducible components

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleGaloisAction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For commutative rings R → S and a scheme X over Spec R, an R-algebra automorphism σ of S acts on the base change X_S (`SchemeOver.baseChange`) through its spectrum map `specMapAlgAut` (with `specMapAlgAut_one`, `specMapAlgAut_mul` and `specMapAlgAut_comp_structureMap`). This gives `galoisActionOnBaseChange`, an action of the opposite group of S ≃ₐ[R] S, because Spec is contravariant. An action by homeomorphisms sends irreducible components to irreducible components (`irreducibleComponentsAction`), giving `galoisActionOnGeometricIrreducibleComponents` (Tag 038J). By `galoisActionOnGeometricIrreducibleComponents_ρ_apply_coe`, its action on a component is the pointwise image under the corresponding scheme automorphism. No field or separable-closure hypothesis is used.

The file also constructs the projection `baseChangeComparison` from the base change along R → T to the base change along R → S, for a tower R → S → T. The module docstring also announces a bijection on geometric components for two choices of separable closures and its Galois equivariance, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038J](https://stacks.math.columbia.edu/tag/038J) | `galoisActionOnGeometricIrreducibleComponents` | galois_action_on_geometric_irreducible_components |
| [038A](https://stacks.math.columbia.edu/tag/038A) | `AlgebraicGeometry.galoisActionOnBaseChange` | For a Galois extension `kbar/k` the group `kbar ≃ₐ[k] kbar` is `Gal(kbar/k)`, and `galoisActionOnBaseChange` is the canonical action of its opposite group on `X_kbar`, induced by the automorphisms `Spec σ` of `Spec kbar` through the defining fibre product. The opposite group appears because `Spec σ ≫ Spec τ = Spec (σ ∘ τ)`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XIII 1.1.1 | `galoisActionOnBaseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleGaloisAction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.baseChangeComparison_naturality`, `AlgebraicGeometry.galoisActionOnGeometricIrreducibleComponents_equivariant`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

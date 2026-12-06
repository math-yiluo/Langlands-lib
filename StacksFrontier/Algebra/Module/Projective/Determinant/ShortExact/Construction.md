# Determinant isomorphism of a short exact sequence

Module `StacksFrontier.Algebra.Module.Projective.Determinant.ShortExact.Construction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `0 → M' → M → M'' → 0`, with maps `f : M' → M` and `g : M → M''`, be short exact (`f` injective, `Function.Exact f g`, `g` surjective) with all three modules finite projective over a commutative ring `R`. `ProjectiveDeterminant.determinantTensorDeterminantEquiv_of_exact` supplies a linear equivalence `γ : det M' ⊗[R] det M'' ≃ det M` together with the formula `γ (x' ⊗ x'') = (⋀f)(x') * y` for every `y` in the exterior algebra of `M` with `(⋀g)(y) = x''`. Here each determinant is the submodule of the exterior algebra annihilated by left multiplication by every degree-one vector, and the product is exterior multiplication.

Projectivity of `M''` splits the sequence, identifying `M` with `M' × M''` compatibly with the inclusion and projection. Transport the determinant equivalence of a product through this splitting. The product formula and the annihilator condition on the first factor give the formula for any exterior lift, not just a lift chosen from the splitting. The returned subtype contains both the equivalence and its formula. The naturality in the sequence that the module docstring announces is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FJB](https://stacks.math.columbia.edu/tag/0FJB) | `determinantTensorDeterminantEquiv_of_exact` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 5.1 | `determinantTensorDeterminantEquiv_of_exact` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Determinant/ShortExact/Construction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `ProjectiveDeterminant.DetSubmodule`, `ProjectiveDeterminant.ExactDetData`, `ProjectiveDeterminant.determinantTensorDeterminantEquiv_naturality`, `ProjectiveDeterminant.exteriorMap_bijOn_detSubmodule`, `ProjectiveDeterminant.exteriorMap_commutes`, `ProjectiveDeterminant.exteriorMap_injective_equiv`, `ProjectiveDeterminant.exteriorMap_mem_detSubmodule`, `ProjectiveDeterminant.naturality_of_detData`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

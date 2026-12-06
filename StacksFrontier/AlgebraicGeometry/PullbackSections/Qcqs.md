# Degree-zero flat base change for quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Y be the fiber product of X and T over S, with projection p to X. Assume S and T are affine, T ⟶ S is flat, X is quasi-compact and quasi-separated, and F is a quasi-coherent module on X. The file compares global sections of F and its pullback to Y.

- `baseAlgebra` and `baseModule` define scalar structures by restriction along the relevant morphisms. `pullbackUnitSections` reads the pullback–pushforward adjunction unit on an open, and `pullbackSectionsHom` further restricts to a chosen open of Y. The accompanying lemmas give semilinearity and compatibility with restriction.
- `exists_linearEquiv_sections_baseChange` identifies the extension of scalars of Γ(X, F) from the global functions on S to the global functions on T with `Γ(Y, p^*F)` by the linear equivalence sending b ⊗ a to `b • p^*a`.

On affine opens the proof uses `affinePullbackSectionsBaseChangeIso` and the pushout of rings of functions. Flatness and a finite affine cover give injectivity on quasi-compact opens. Quasi-separatedness makes the pairwise intersections quasi-compact, allowing the gluing argument for surjectivity.

This is part (2) of Tag 02KH in degree zero. The module docstring also announces the form of the comparison over the rings of global functions of X and Y and its naturality in the module; these are not in the file.

Stacks Project references are Tag 02KH, Tag 01I9, and Tag 0CDX.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackSections/Qcqs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 17 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SectionsBaseChange.isBaseChange_appTop_pullbackSections`, `Stacks.AlgebraicGeometry.SectionsBaseChange.isBaseChange_appTop_pullbackSections_of_flat`, `Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom_apply`, `Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections_naturality_module`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

# Pullback of invertible modules on schemes

Module `StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Invertible sheaves of modules stay invertible under pullback along any morphism of schemes. The proof uses local trivializations and a comparison between restriction and pullback.

## Comparisons and results

- `Stacks.Modules.restrictPullbackIso` is a natural isomorphism for f : X ⟶ Y and opens V ⊆ f⁻¹(U). Restricting f* to V is naturally isomorphic to restricting to U and then pulling back along V ⟶ U. `restrictPullbackObjIso` evaluates the comparison at a module.
- `overIsoUnitOfRestrictIsoUnit` turns a trivialization of L on the open subscheme U into a trivialization on the localized site `Over U`.
- `exists_restrict_iso_unit_of_isInvertible` gives an open cover of Y, indexed by its points, on which an invertible L restricts to the structure sheaf. `isInvertible_pullback` gives invertibility of the pulled-back module.

The restriction comparison uses the composition isomorphism for pullbacks of module sheaves and the comparison with restriction along open immersions. To prove invertibility, take the inverse images of a trivializing cover, use this comparison and the pullback isomorphism for the structure sheaf, then apply the criterion for invertibility from local trivializations.

The theorems use the library class `Stacks.SheafOfModules.IsInvertible`. Trivializations on open subschemes are used for pullback, while the invertibility criterion uses trivializations on `Over U`. The proof only requires the two directions of the local triviality criterion and the pullback and restriction comparisons. The module docstring also announces an instance form of `isInvertible_pullback`, which is not in the file.

References are Stacks Project Tag 0B8M for local triviality, Tag 01CT for invertibility under pullback, Tag 01CD for the tensor comparison in the usual proof, and Tag 01MU for the existing conversion from localized-site to open-subscheme trivializations.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackInvertible/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Modules.instIsInvertiblePullbackObj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

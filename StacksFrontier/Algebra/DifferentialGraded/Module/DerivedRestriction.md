# Restriction of scalars and evaluation at one for differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : A → B` be a map of differential graded algebras over a commutative ring, with the algebras and modules in the common universe. The construction `DifferentialGraded.Bimodule.regular φ` gives the differential graded `(A,B)`-bimodule with underlying right regular module of `B` and left action `regularBimoduleStructure φ` by multiplication by `φ(a)` (`regularBimoduleStructure_action`). The latter is obtained from `regularLeftModule` through its action on the underlying cochain complex.

For a right differential graded `B`-module `N`, homogeneous right-linear maps of degree n out of the regular module are identified with elements of degree n of `N` by `DifferentialGradedModule.regularHomogeneousEquiv`, which sends `x` to the map `b ↦ x b`; its inverse is evaluation at `1`. The differential and the right `A`-action on these maps correspond to the original differential and the action restricted through `φ`. This gives `regularHomModuleData`, the restriction of scalars as a presentation of the internal Hom. The isomorphisms `homModuleRegularIso` and `homModuleFunctorRegularIso` give the evaluation comparison on modules and naturally. The isomorphism `homHomotopyFunctorRegularIso` follows by descending it to the quotient by homotopies, using `homHomotopyDescent`: the internal Hom functor on homotopy categories is the descent of the one on modules.

The functors `restrictScalarsFunctor` and `restrictScalarsHomotopyFunctor` use the same underlying complexes and maps, with scalars restricted. Restriction therefore takes quasi-isomorphisms to quasi-isomorphisms (`quasiIsomorphisms_restrictScalarsHomotopyFunctor_map`). The localization universal property defines `derivedRestriction`, and `derivedRestrictionFactorization` identifies its composite with the homotopy-to-derived localization with restriction before localization. The evaluation comparison here is on modules and on homotopy categories, not an identification of derived Hom functors. The module docstring also lists lemmas that restriction leaves the underlying cochain complex and cochain map unchanged, and that internal Hom out of the regular bimodule, followed by localization, inverts quasi-isomorphisms; these statements are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `regularBimoduleStructure` | the regular bimodule structure |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `regularHomogeneousEquiv` | evaluation at one, degreewise |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `restrictScalarsFunctor` | restriction of scalars as a functor |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `restrictScalarsHomotopyFunctor` | restriction of scalars on homotopy categories |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `derivedRestriction` | restriction of scalars on derived categories |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `derivedRestrictionFactorization` | the factorization of derived restriction |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `regularHomModuleData` | restriction of scalars presents the internal hom |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `homModuleRegularIso` | evaluation at one |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `homModuleFunctorRegularIso` | evaluation at one is natural |
| [0FQQ](https://stacks.math.columbia.edu/tag/0FQQ) | `homHomotopyDescent` | descent of the functor on DG modules |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `homHomotopyFunctorRegularIso` | evaluation at one on homotopy categories |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `regular` | the regular bimodule |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.8.6 | `restrictScalarsFunctor` | more general |
| EGA | III 7.2.2 | `regularHomModuleData` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 45 are kept. The 6 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.Homotopic.restrictScalars`, `DifferentialGradedModule.quasiIsomorphisms_isInvertedBy_homToDerivedCategory_regular`, `DifferentialGradedModule.restrictScalarsFunctor_comp_forget`, `DifferentialGradedModule.restrictScalarsHom_toCochainMap`, `DifferentialGradedModule.restrictScalarsHomotopyFunctor_map_toHomotopyCategory_map`, `DifferentialGradedModule.restrictScalars_toCochainComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.

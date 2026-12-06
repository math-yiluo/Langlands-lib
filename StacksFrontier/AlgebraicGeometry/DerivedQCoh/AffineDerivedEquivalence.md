# The affine derived equivalence for quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineDerivedEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, the unbounded derived category of `R`-modules is equivalent to the full subcategory of the derived category of modules on `Spec R` with quasi-coherent cohomology. The functors are derived sheafification `derivedTilde` and the restriction of derived global sections `derivedGlobalSectionsQuasicoherent`. The file also proves that the canonical comparison from the derived category of quasi-coherent modules on `Spec R` to this subcategory is an equivalence. These are assertions of Tag 06Z0.

`isIso_derivedTildeGlobalSectionsAdjunction_unit` uses the affine vanishing comparison for unbounded complexes obtained by termwise sheafification, which shows that global sections computes derived global sections there. The adjunction restricts to quasi-coherent cohomology (`derivedTildeQuasicoherentAdjunction`), and invertibility of its unit gives fullness and faithfulness of derived sheafification (the instances `derivedTilde_full` and `derivedTilde_faithful`). `isZero_of_isZero_derivedGlobalSectionsQuasicoherent_obj` supplies zero detection by the right adjoint: if derived global sections is zero then the object with quasi-coherent cohomology is zero. For the triangulated adjunction these facts suffice for equivalence. The abelian equivalence of modules with quasi-coherent sheaves on an affine scheme then gives the assertion about the canonical derived comparison. The invertibility of the counit on objects with quasi-coherent cohomology and the unconditional description of the essential image, which the module docstring lists, are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Z0](https://stacks.math.columbia.edu/tag/06Z0) | `isIso_derivedTildeGlobalSectionsAdjunction_unit` | canonical unit isomorphism |
| [06Z0](https://stacks.math.columbia.edu/tag/06Z0) | `derivedTilde_isEquivalence` | sheafification equivalence |
| [06Z0](https://stacks.math.columbia.edu/tag/06Z0) | `derivedGlobalSectionsQuasicoherent_isEquivalence` | global sections equivalence |
| [06Z0](https://stacks.math.columbia.edu/tag/06Z0) | `derivedQuasicoherentComparison_isEquivalence` | comparison equivalence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineDerivedEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 8 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_derivedTildeGlobalSectionsAdjunction_counit_app`, `Stacks.DerivedQCoh.exists_iso_derivedTilde_of_isDQCoh'`, `Stacks.DerivedQCoh.isDQCoh_iff_exists_iso_derivedTilde'`, `Stacks.DerivedQCoh.isEquivalenceOntoDQCoh`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

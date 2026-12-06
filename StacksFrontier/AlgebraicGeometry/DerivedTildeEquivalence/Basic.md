# Derived global sections and the termwise comparison

Module `StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X with a morphism to Spec A, A a commutative ring, and any chosen models of the derived categories, the functor of derived `A`-linear global sections commutes with shifts (`derivedGlobalSectionsOver_commShift`) and is triangulated (`derivedGlobalSectionsOver_isTriangulated`), being a right derived functor out of a category with K-injective resolutions. `globalSectionsComplexComparison` is the canonical map in `D(A)` from the complex obtained by taking global sections term by term to derived global sections of the object represented by the original complex. `globalSectionsComplexComparisonNatTrans` packages this as a natural transformation on complexes, and `globalSectionsComplexComparisonNatTrans_app` identifies its components with `globalSectionsComplexComparison`.

Over `Spec R`, `moduleSpecΓIsoGlobalSectionsOver` identifies the section functor on module sheaves with the right adjoint of the associated-sheaf functor; the two are equal. In particular `tildeGlobalSectionsComplexUnit` is a natural isomorphism from a complex of `R`-modules to the termwise global sections of its associated sheaf complex, obtained degreewise from the underived affine equivalence (`tildeGlobalSectionsComplexUnit_isIso`). This is an underived sections comparison on complexes, not invertibility of the general derived comparison.

`derivedGlobalSectionsQuasicoherent` restricts the derived functor to objects with quasi-coherent cohomology, with the corresponding shift and triangulated instances. The map from global cycles to cohomology classes listed in the module docstring is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.globalSectionsCyclesToHomology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

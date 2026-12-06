# Unbounded derived global sections over an affine base

Module `StacksFrontier.AlgebraicGeometry.DerivedGlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `exists_quasiIso_isKInjective` resolves every integer cochain complex of 𝒪ₓ-modules by a K-injective one. The pointwise right-derived criterion gives `Scheme.Modules.hasRightDerivedFunctor` for any functor out of the homotopy category, with respect to quasi-isomorphisms. For X → Spec A, `globalSectionsOver` takes sections and restricts scalars to A. Applying it to complexes and localizing the target gives `homotopyGlobalSectionsOver`. Its total right derived functor is `derivedGlobalSectionsOver`, with comparison `derivedGlobalSectionsOverUnit` and the right-derived universal property. No boundedness of the complex is assumed. The derived categories of X.Modules and of A-modules are taken at free `HasDerivedCategory` instances with independent morphism universes. The module docstring also lists the structure sheaf placed in degree zero as an object of D(𝒪ₓ); that definition is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedGlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.derivedUnitObject`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

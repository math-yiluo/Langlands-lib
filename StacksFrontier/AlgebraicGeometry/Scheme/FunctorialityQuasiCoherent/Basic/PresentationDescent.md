# Transporting module presentations and comparing sections over open immersions

Module `StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.PresentationDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Pullback along an isomorphism of schemes sends the unit module to the unit module (`isIso_pullbackObjUnitToUnit_schemeIso`) and, being a left adjoint, preserves colimits, so it transports a presentation of a sheaf of modules (the private `presentationPullbackOfSchemeIso`, which maps the presentation along `pullbackFunctor`, the pullback functor written between categories of `SheafOfModules`). The private algebraic lemmas `isLocalizedModule_of_ringEquiv_semilinear` and `isLocalizedModule_restrictScalars_powers_algebraMap` transport module localization across semilinear equivalences over a ring isomorphism, and through restriction of scalars when the powers of `f` are replaced by the powers of its image.

For an open immersion `j`, `gammaPullbackImageIso` identifies sections of the pullback on an open of the source with sections of the original sheaf on its image. It commutes with restrictions (`gammaPullbackImageIso_hom_naturality`) and is semilinear for the section-ring isomorphism `gammaImageRingEquiv` (`gammaPullbackImageIso_hom_semilinear`). These are the transport tools for the basic-open localization argument. The module docstring also announces the tilde description on basic opens inside a presentation chart and the descent of section localization along a finite basic-open cover; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/PresentationDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 19 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

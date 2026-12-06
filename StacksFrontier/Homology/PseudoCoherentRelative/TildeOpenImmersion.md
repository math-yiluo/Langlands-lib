# Restriction of associated sheaves along affine open immersions

Module `StacksFrontier.Homology.PseudoCoherentRelative.TildeOpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map φ : R → S whose map on spectra is an open immersion, `tildeRestrictIso` identifies, naturally in the R-module M, the restriction of M^~ along `Spec φ` with (S ⊗_R M)^~. The comparison comes from uniqueness of left adjoints, using `pushforwardGammaIso`: the global sections of a pushforward along `Spec φ` are the global sections with scalars restricted along φ. The latter description holds for any ring map.

`tildeRestrictComplexIso` and `restrictTildeComplexIso` apply the comparison degreewise to complexes. `restrictModulesIsoRestrictFunctor` identifies restriction to an open subscheme U, as a pushforward along the inclusion of opens, with restriction along the open immersion `U.ι`; `restrictModulesIsoRestrictFunctorComp` and `restrictComplexIsoRestrictFunctor` compose it with a further restriction along an open immersion Y → U. The instance `additive_restrictFunctor` records that restriction along an open immersion is additive.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/TildeOpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

# Sections of a module restricted to an open subscheme

Module `StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open `U` of a scheme `X` and an `𝒪_X`-module `G`, `restrictIsoPullback` identifies Mathlib's restriction of `G` along the open immersion `U.ι` with the library's module pullback along `U.ι`; it is Mathlib's `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` at `G`. `restrictGlobalSectionsIso` evaluates this isomorphism on global sections: `Γ(U.ι^* G, ⊤) ≅ Γ(G, U.ι ''ᵁ ⊤)`. `sectionOfRestrictGlobalSection` then turns a global section of the pullback into an element of `Γ(G, U)`, by the restriction map of `G` along the equality `U.ι ''ᵁ ⊤ = U`; this last step is a transport map, not an isomorphism of modules, since the two opens are equal but not the same term. No quasi-coherence is assumed, and nonvanishing loci are not treated. The module docstring also lists a compatibility with pulled-back global sections and two identifications by `rfl`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AmplePullbackPart1.modulePullback_obj_eq_pullback_obj`, `Stacks.AmplePullbackPart1.pullbackGlobalSection_eq`, `Stacks.AmplePullbackPart1.pullbackPushforwardAdjunction_unit_app_top`, `Stacks.AmplePullbackPart1.restrictGlobalSections_eq`, `Stacks.AmplePullbackPart1.sectionOfRestrictGlobalSection_pullbackGlobalSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

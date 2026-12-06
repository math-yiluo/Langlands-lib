# Derived internal Hom out of a derived tensor product on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCurryingOnARingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), with sheafification of abelian sheaves on the opens of X, `WEqualsLocallyBijective`, and an additive tensor product of 𝒪_X-modules whose total tensor complexes exist; everything lives in one universe u. For K, L, M in D(𝒪_X) the file gives the isomorphism of Tag 08DJ

RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗^L L, M).

`derivedCurryIso` is this isomorphism at a triple of objects. `derivedCurryNatIso` bundles it as an isomorphism between the trifunctors `iteratedDerivedSheafHomFunctor` and `derivedTensorSheafHomFunctor` on `derivedTriples` = D(𝒪_X)ᵒᵖ × D(𝒪_X)ᵒᵖ × D(𝒪_X); `derivedCurryNatIso_hom_app` identifies its components, and `derivedCurryIso_natural` writes the naturality square for morphisms k : K' → K, l : L' → L, m : M → M' with `derivedSheafHomMap` and `derivedTensorMap`.

`derivedSheafHomTensorEquiv_eq_globalSectionsCurry` shows that the bijection Hom(K, RSheafHom(L, M)) ≅ Hom(K ⊗^L L, M) of Tag 08DI is `derivedCurryIso` read on H⁰ of derived global sections, both sides identified with Hom groups by Tag 08DK; `derivedSheafHomTensorEquiv_globalSections` is its elementwise form, and `derivedSheafHomTensorEquiv_eq` says the 08DI bijection is the ringed-site one.

Nothing is proved anew: the constructions are the ringed-site ones (`RingedSite.derivedCurryIso`, `RingedSite.derivedCurryNatIso`, …) read on the site of opens `ringedSite Rc`, and `derivedSheafHomTensorEquiv_eq` and `derivedSheafHomTensorEquiv_eq_globalSectionsCurry` hold by `rfl`. The module docstring also announces the isomorphism packaged as one structure and its comparison with the currying isomorphism of complexes; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCurryingOnARingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 10 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.DerivedCurryingData`, `Stacks.SheafOfModules.DerivedCurryingData.ctorIdx`, `Stacks.SheafOfModules.DerivedCurryingData.globalSections`, `Stacks.SheafOfModules.DerivedCurryingData.mk`, `Stacks.SheafOfModules.DerivedCurryingData.natIso`, `Stacks.SheafOfModules.DerivedCurryingData.natIso_app`, `Stacks.SheafOfModules.derivedCurryIso_comparison`, `Stacks.SheafOfModules.derivedCurryingData`, `Stacks.SheafOfModules.derivedSheafHomGlobalSectionsEquiv_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

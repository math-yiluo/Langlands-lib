# Localization and finite presentation under ring equivalence

Module `StacksFrontier.Algebra.Module.RingEquivTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For commutative rings, `RingEquiv.finitePresentation` records that a ring equivalence is a finitely presented ring map, by viewing it as an algebra equivalence. Given a ring equivalence `e : S' ≃+* S` matching a submonoid p′ of S′ with p, additive equivalences of sources and targets compatible with the scalars through e, and maps f, f′ intertwined by them, `IsLocalizedModule.of_ringEquiv` shows that f′ is a localization at p′ when f is one at p. The map compatibility transports the localization axioms via those identifications.

`Module.FinitePresentation.of_isLocalizedModule_of_isLocalization` transfers finite presentation between two localizations of the same module at the same submonoid over two models of the localized ring. The comparison uses the canonical algebra equivalence of the rings and the canonical linear equivalence of the localized modules, compatible with the extended scalar actions, and then applies `finitePresentation_of_ringEquiv` from `StacksFrontier.Algebra.Module.FinitePresentation.Transport`. The rings, modules and localizations may lie in independent universes.

The module docstring also announces the transport of `Module.Finite` along a ring isomorphism with a compatible additive isomorphism, and of finite presentation of an algebra; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/RingEquivTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.FinitePresentation.of_ringEquiv`, `Module.Finite.of_semilinearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

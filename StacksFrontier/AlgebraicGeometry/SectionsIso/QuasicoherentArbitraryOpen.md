# Sections on arbitrary opens after affine base change

Module `StacksFrontier.AlgebraicGeometry.SectionsIso.QuasicoherentArbitraryOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `p : Y ⟶ X`, `k : Y ⟶ T` be the pullback of `iX : X ⟶ S` along `q : T ⟶ S`, with S and T affine, and let F be quasi-coherent on X; write A = Γ(S, ⊤) and B = Γ(T, ⊤). If B is flat and finitely presented as an A-module, the canonical map `sectionsBaseChangeMap` from B ⊗_A Γ(F, U) to the sections of `p^* F` over `p⁻¹U` is injective (`Stacks.Tag0CKW.injective_sectionsBaseChangeMap`) and bijective (`bijective_sectionsBaseChangeMap`) for every open U of X, with no hypothesis on X. `bijective_sectionsBaseChangeMap_of_isFiniteLocallyFree` gives the same when q is finite locally free, which supplies the two algebraic hypotheses.

The proof covers U by all the affine opens it contains (`le_iSup_affineOpensIn`), over which the comparison is already bijective, and writes the sheaf condition on that cover as an exact sequence of A-modules (`exact_pi_baseResHom`). Flatness keeps it exact after tensoring with B, while finite presentation lets tensoring commute with the potentially infinite products of section modules (Tag 059K). On the pairwise intersections, which need not be affine, only injectivity is used, and injectivity is itself deduced from the affine case alone. No quasi-compactness assumption on U is needed. The module docstring also lists the case U = ⊤ for finite locally free q as a separate result; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionsIso/QuasicoherentArbitraryOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Tag0CKW.bijective_globalSectionsBaseChange_of_finiteLocallyFree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# Support of pushforward along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.TwistedSheaf.PushforwardTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion `i : Z ⟶ X` and a module G on Z, `supp_pushforward_of_isClosedImmersion` gives `Supp(i_*G) = i(Supp G)` as subsets of X. At points `i(z)`, `nontrivial_stalk_pushforward_iff` compares the stalks using the stalk isomorphism for an inducing map on the underlying spaces; `mem_supp_pushforward_iff` converts it to support membership. Away from the closed image, `notMem_supp_pushforward_of_notMemRange` uses the zero stalk of the topological pushforward there. No coherence hypothesis is needed.

The module docstring describes the twist of a direct image, its Euler characteristic and the invariance of support dimension and nowhere density; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistedSheaf/PushforwardTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 4 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

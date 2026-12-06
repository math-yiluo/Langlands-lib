# The derived dual of a perfect object is a left dual

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectDualLeftDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), and give D(𝒪_X) the monoidal structure `derivedMonoidalStructure Rc` (by `letI`, not an instance). For K in D(𝒪_X), `derivedSheafHomComposition_structureSheaf_whiskerRight_comp_derivedSheafHomCounit` is the composition law `compositionApplicationLaw` at intermediate object 𝒪_X, with the inner application rewritten as the evaluation ε : K^∨ ⊗^L K → 𝒪_X (`derivedDualEvaluation`).

`exactPairingDerivedDual` takes K perfect on the site of opens (`(ringedSite Rc).IsPerfect K`) and gives an `ExactPairing K K^∨` with K^∨ = RSheafHom(K, 𝒪_X), coevaluation η = `derivedDualCoevaluation` and evaluation ε: both triangle identities hold, so K^∨ is a left dual of K in the sense of Tag 0FFP (Tag 0FPC). It is `exactPairingDerivedDualOfCompositionLaw` fed with the first theorem. As the module docstring explains, the first triangle identity combines the defining property of η, the unit law of the application morphism and this composition law; the second follows because ε detects endomorphisms of K^∨.

`exactPairingDerivedDual` is a definition marked `instance_reducible`, not an instance. The module docstring also lists a separate statement of Tag 0FPC, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualLeftDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedDual_isLeftDual`, `Stacks.SheafOfModules.exactPairingDerivedDual_coevaluation'`, `Stacks.SheafOfModules.exactPairingDerivedDual_evaluation'`, `Stacks.SheafOfModules.isPerfect_derivedStructureSheaf_space`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

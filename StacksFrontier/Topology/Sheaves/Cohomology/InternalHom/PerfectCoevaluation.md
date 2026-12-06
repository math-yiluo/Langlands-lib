# The coevaluation of a perfect object of D(𝒪_X)

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.PerfectCoevaluation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`) and K an object of D(𝒪_X) with dual K^∨ = RSheafHom(K, 𝒪_X). Perfectness is `(ringedSite Rc).IsPerfect K`, the site-level notion of Tag 08G5 on the site of opens. The additivity of the tensor product and the total tensor complexes come from file-local instances, and the monoidal spelling (⊗, 𝟙_, α, λ, ρ) is that of `derivedMonoidalStructure`, the structure of Tag 0FPT with the derived tensor product as tensor product.

## Main definitions and results

- `isIso_derivedTensorDualToSheafHom_self`: for K perfect, the canonical map K ⊗^L K^∨ → RSheafHom(K, K) of Tag 08I1 is an isomorphism (Tag 08DQ at M = K).
- `derivedDualCoevaluation Rc K hK`: the coevaluation η : 𝒪_X → K ⊗ K^∨, the section corresponding to id_K followed by the inverse of that isomorphism. `derivedDualCoevaluation_comp` says that η followed by the canonical map is that section, `RingedSite.derivedIdentitySection`.
- `eq_id_of_whiskerRight_comp_derivedDualEvaluation`: for any K, an endomorphism c of K^∨ with (c ▷ K) ≫ ε = ε is the identity, where ε is `derivedDualEvaluation`; this is the injectivity of the bijection of Tag 08J8.
- `exactPairingDerivedDualOfEvaluationCoevaluation`: for K perfect, the first triangle identity (η ▷ K) ≫ α ≫ (K ◁ ε) = λ ≫ ρ⁻¹, given as a hypothesis, makes (K, K^∨) an exact pairing; the second identity follows from the previous result.
- `derivedDualCoevaluation_triangle`: the first triangle identity follows from two hypotheses, the equation (E1) that the canonical map whiskered by K followed by the application RSheafHom(K, K) ⊗^L K → K (`derivedSheafHomCounit`) equals α ≫ (K ◁ ε) ≫ ρ, and a unit law for the application morphism. `derivedDualCoevaluation_triangle_of_applicationLaw` discharges the unit law with `derivedSheafHomCounit_unit_law_monoidal'`, and `exactPairingDerivedDualOfApplicationLaw` gives the exact pairing from (E1) alone.

## Watch for

Equation (E1) is a hypothesis of the last three declarations and is not proved in the file; the module docstring says it follows from a composition law proved elsewhere. Mathlib's `ExactPairing K K^∨` is Stacks' statement that K^∨ is a left dual of K. The two exact pairings are definitions marked `instance_reducible`, not instances.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectCoevaluation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exactPairingDerivedDualOfApplicationLaws`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

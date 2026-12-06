# The property-(I) filtration on the resolution totalization

Module `StacksFrontier.Algebra.DifferentialGraded.Module.ResolutionFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R and M a right DG A-module, all in one universe. The object to be filtered is I = ∏ⱼ Iⱼ[−j] (`resolutionTotal M`), the product totalization of the shifted modules of the resolution tower; `resolutionStep`, `resolutionSubHom`, `resolutionQuotHom` and `resolutionSes` give the admissible short exact sequence 0 → I'ᵢ → Iᵢ → I''ᵢ → 0 of the i-th resolution step. The p-th stage `ResolutionFiltration.stage M p`, with underlying submodule `ResolutionFiltration.carrier M p`, is cut out by conditions on components: at stage 2i the components before i vanish; at stage 2i+1 moreover the component at i lies in the image of I'ᵢ. The differential preserves these conditions (`carrier_d_mem`): in the boundary component the twist from the previous component vanishes.

The inclusions `incl M p` are admissible (`stage_admissible`) via graded retractions that modify a single component (`modify`), using the original splitting at even p and zeroing at odd p. The even-stage quotient is I''ᵢ[−i] and the odd-stage quotient is I'ᵢ[−i]: `pieceMapEven` and `pieceMapOdd` are surjective with kernel the next stage (`pieceMapEven_surjective`, `pieceMapEven_ker`, `pieceMapOdd_surjective`, `pieceMapOdd_ker`), and their targets are products of shifts of the character dual of A; `piece` bundles them for each p.

The filtration is separated (`stage_separated`) because every component eventually vanishes in the filtration, and complete degreewise (`stage_complete`) because a compatible family has stabilized j-th component by step 2j+2. At an odd step the remaining congruence follows from the single transition to the next step. This gives `DifferentialGradedModule.resolutionPropertyIFiltration`, a `PropertyIFiltration` of I, which is one half of Tag 09KU; the file does not prove that the augmentation into the totalization is a quasi-isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/ResolutionFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 89 declarations of the source file 81 are kept. The 8 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.ResolutionFiltration.carrier_zero`, `DifferentialGradedModule.ResolutionFiltration.mem_carrier`, `DifferentialGradedModule.ResolutionFiltration.single_mem_grading`, `DifferentialGradedModule.ResolutionFiltration.single_smul`, `DifferentialGradedModule.ResolutionFiltration.stageRetract_toFun`, `DifferentialGradedModule.ResolutionFiltration.π_eq_zero_of_mem_carrier`, `DifferentialGradedModule.resolutionQuotShift_toFun`, `DifferentialGradedModule.resolutionSubShift_toFun`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

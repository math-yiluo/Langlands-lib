# Nonvanishing of tensor products of sections

Module `StacksFrontier.AlgebraicGeometry.AmpleFromAffineNonvanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For module sheaves on a ringed space, `tensorSections` defines the tensor of global sections by taking their elementary tensor on each open and mapping to the sheafified tensor product. Naturality of the sheafification unit makes those values compatible, and `tensorSections_eval` records the formula.

Over a field, `tmul_ne_zero_of_ne_zero` proves that a pure tensor of nonzero vectors is nonzero by evaluating two nonzero coordinates. For modules over a local ring `(R, 𝔪)`, `tmul_notMem_maximalIdeal_smul_top_iff` reduces modulo `𝔪` and identifies the result with the tensor of the two fibre classes. Thus the tensor has nonzero fibre class exactly when both factors do.

On a ringed space with local stalks, `nonvanishingLocus_tensorSections` combines the pure-tensor formula on stalks with that criterion to give `X_(s ⊗ t) = X_s ∩ X_t`, without invertibility of either module. For an invertible module, `maximalIdeal_smul_top_ne_top_of_isInvertible` uses the existence of a local section with nonzero fibre class to show that `𝔪_x L_x` is a proper submodule. The existence results of Tags 09NC and 09ND and the lemma on generating sections, announced in the module docstring, are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.5.3 | `nonvanishingLocus_tensorSections` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleFromAffineNonvanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 8 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_globallyGenerated_affine_nonvanishing`, `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one`, `Stacks.SheafOfModules.exists_generatingSection_nonvanishing`, `Stacks.SheafOfModules.exists_notMem_maximalIdeal_smul_top_of_span_eq_top`, `Stacks.SheafOfModules.finiteTensor`, `Stacks.SheafOfModules.finiteTensorSection`, `Stacks.SheafOfModules.isAffineOpen_inf_nonvanishingOpen_finiteTensor`, `Stacks.SheafOfModules.isInvertible_finiteTensor`, `Stacks.SheafOfModules.mem_maximalIdeal_smul_top_iff_of_module_eq`, `Stacks.SheafOfModules.nonvanishingLocus_finiteTensorSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.

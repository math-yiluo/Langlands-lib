# Stage maps for a triangular dg cell decomposition

Module `StacksFrontier.Algebra.DifferentialGraded.Module.GradedCellFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring and M a right DG A-module. The file defines the structure `DifferentialGradedModule.ExhaustiveCellData`. It specifies graded, right-action-compatible linear coordinates of M in a direct sum of layers indexed by the natural numbers. It assumes left orthogonality of those layers to acyclics and two differential conditions: the differential preserves vanishing of coordinates from k upward, and on the top coordinate k of a truncated element it acts by the layer differential. There is no uniform bound on the layer indices.

The carrier of stage k (`ExhaustiveCellData.stage`) consists of elements whose coordinates vanish from k onward. It is a differential graded submodule. The inclusion into stage k+1 is admissible (`isAdmissibleMono_stageIncl`) because truncating the coordinates gives a graded right-linear retraction; it need not be a chain retraction. The k-th coordinate defines a chain map `layerHom` from stage k+1 to layer k, surjective (`layerHom_surjective`) with kernel the preceding stage (`layerHom_ker`): a vector supported in the single k-th coordinate supplies a preimage. In particular `stageOneIso` identifies stage 1 with layer 0.

The file also computes the differential on a direct sum of shifts of the algebra componentwise, as (−1)^|kⱼ| d_A on the j-th summand (`directSumShifts_d_apply`).

The base ring, the algebra and the modules live in one universe. The module docstring describes a bounded variant of the data and the resulting left orthogonality; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/GradedCellFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 59 declarations of the source file 45 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

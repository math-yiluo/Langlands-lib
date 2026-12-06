# Laurent algebra of an invertible module sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LaurentAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site whose underlying ring presheaf is a sheaf, and L an invertible `𝒪`-module sheaf. Assume weak sheafification of abelian groups and that the weak equivalences are the locally bijective maps. In `Stacks.SheafOfModules.TensorPower`, `laurentAlgebra` is the graded algebra with piece `L^(⊗n)` in every integer degree n, including negative degrees, and with unit `oneSection` equal to 1 in degree zero.

`mulBilinear` multiplies local sections of degrees `n, m` by sending their tensor section through `coherentMulIso` to the degree-`n + m` piece. `mulBilinear_assoc`, `mulBilinear_one_mul`, and `mulBilinear_mul_one` follow by evaluating the tensor-power coherence identities on local tensor sections and comparing the indices by `heq_reindex`. The corresponding braiding identity proves `mulBilinear_comm`, restated as `laurentAlgebra_mul_comm`: swapping two homogeneous sections gives the same product after identifying degrees `n + m` and `m + n`. The construction concerns the family of homogeneous sheaves with its algebra laws, not a relative spectrum.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LaurentAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

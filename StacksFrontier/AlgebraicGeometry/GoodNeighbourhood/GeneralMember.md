# Properties of general vectors in a finite-dimensional space

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GeneralMember`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-dimensional vector space `V` over a field `k`, `coordPoint` turns a tuple of coordinates in the chosen basis into a rational point of affine space. The predicate `GeneralIn k V P` asks for a nonempty open in that space and finitely many nonzero linear forms on `V`: `P` must hold on vectors whose coordinate points lie in the open and on which every form is nonzero.

`GeneralIn.and` intersects the two opens, using irreducibility of affine space (`irreducibleSpace_affineSpace`, read off the parameter space of the divisor family `auxFamily` on Spec k), and combines the two lists of forms. `GeneralIn.forall_fin` iterates this construction from `generalIn_true`, and `GeneralIn.mono` passes to a weaker predicate. Avoiding a proper subspace is general (`GeneralIn.of_notMem`), since it lies in the kernel of a nonzero linear form. The condition gives a witness by `GeneralIn.exists` when `k` is infinite, using a rational point avoiding the prescribed hyperplanes. Infinitude is not part of the definition itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/GeneralMember.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

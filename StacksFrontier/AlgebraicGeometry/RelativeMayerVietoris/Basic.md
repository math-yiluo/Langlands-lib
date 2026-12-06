# The underived Mayer–Vietoris kernel for two opens

Module `StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme module F and opens U and V, write `pushRestrict F U` for restriction to U followed by pushforward to the ambient scheme. `mvRes` maps the analogous object on U ∪ V into the biproduct of the objects on U and V by restriction. `mvDiff` maps that biproduct to the object on U ∩ V by the difference of restrictions. Their composite is zero.

On sections over any open T, this is restriction to U∩T and V∩T followed by the difference on U∩V∩T. The sheaf condition gives injectivity of the first map (`injective_mvRes_app`) and glues any pair in the kernel of the second (`exists_mvRes_app`). So the kernel lift `mvKernelLift` is invertible (`isIso_mvKernelLift`, checked on sections), giving `mayerVietorisIso` from the object on U ∪ V to the kernel of the difference map: the degree-0 case of the Mayer–Vietoris sequence in the proof of Tag 01LC. This identifies the underived kernel; it does not claim surjectivity of the difference map on sections.

The module docstring also lists a lemma that the isomorphism followed by the kernel inclusion is `mvRes`; that lemma is not in the file, but it follows from `mayerVietorisIso_hom` and `mvKernelLift_comp_ι`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeMayerVietoris/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 29 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeMayerVietoris.mayerVietorisIso_hom_comp_ι`, `Stacks.AlgebraicGeometry.RelativeMayerVietoris.mayerVietorisIso_hom_comp_ι_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

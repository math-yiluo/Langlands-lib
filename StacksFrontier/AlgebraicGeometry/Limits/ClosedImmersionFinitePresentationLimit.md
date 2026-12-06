# A closed subscheme as a limit of finitely presented closed subschemes

Module `StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionFinitePresentationLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal-sheaf datum K on Y, the file uses the cofiltered opposite poset of finitely presented closed subschemes whose ideals are bounded by K. Its objects are closed immersions of finite presentation, and its transitions are closed immersions. The condition `IsSupOfFinitePresentation` says that K is the supremum of these ideals. The file gives an affine-section criterion for this condition.

For a closed immersion g : Z ⟶ Y with kernel K, the inclusions of the smaller ideals in the kernel give a cone over the finite-presentation stages. Conversely, for any cone, every stage ideal lies in the kernel of its structure map. The supremum hypothesis then gives factorization through Z; uniqueness follows from monomorphy of closed immersions. This proves `isLimit_finitePresentationCone`, a limit in the category `Over Y`, and `isLimit_finitePresentationCone_ker` takes K to be the kernel of g. The supremum hypothesis is not removed by the limit construction. The proof of that hypothesis on an affine scheme, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ClosedImmersionFinitePresentationLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 17 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finitePresentation_subschemeι_ofIdealTop`, `AlgebraicGeometry.isLimit_finitePresentationCone_of_isAffine`, `AlgebraicGeometry.isSupOfFinitePresentation_of_isAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

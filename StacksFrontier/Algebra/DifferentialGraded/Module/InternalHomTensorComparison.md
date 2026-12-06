# The evaluation comparison from ordinary tensor to internal Hom

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomTensorComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be differential graded algebras over a commutative ring R, all in one universe, T a differential graded (A, B)-bimodule and S = Hom^•_B(T, B) its internal Hom dual with the (B, A)-bimodule structure `homDualBimodule`. For a right differential graded B-module N, the pairing `evalPair` sends homogeneous y and f to the homogeneous map t ↦ y · f(t). The R-bilinear map `evalTotal` assembles those degreewise maps through the direct sum decompositions of N and of S, with values in the chosen presentation of Hom^•_B(T, N). On homogeneous elements it checks addition of degrees, right A-linearity, B-balancing and the signed Leibniz rule d(y·f) = dy·f + (−1)^q y·df, and then extends by linearity, giving the balanced bilinear chain map `evalBalanced`. The balanced tensor universal property gives `DifferentialGraded.Bimodule.evalHom`, the map c_N : N ⊗_B S ⟶ Hom^•_B(T, N) of right differential graded A-modules, with y ⊗ f ↦ (t ↦ y · f(t)) (`evalHom_pure`).

Postcomposing target maps commutes with this pairing (`homModuleFunctor_map_evalTotal`), so it gives a natural transformation `evalModuleNatTrans` on differential graded modules. It descends to the homotopy categories as `evalHomotopyNatTrans`; `evalToDerivedCategoryNatTrans` then localizes the target only. Its source category is still the homotopy category of B-modules. This file does not construct the comparison between derived functors, or prove that the pairing is invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomTensorComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

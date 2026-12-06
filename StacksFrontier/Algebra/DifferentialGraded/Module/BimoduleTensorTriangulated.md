# The triangulated quotient lift of tensoring with a DG bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorTriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let N be a DG (A, B)-bimodule. The tensor functor M ↦ M ⊗_A N on DG modules commutes with integer translation via the instance `DifferentialGraded.Bimodule.tensorCompFunctorCommShift'`. Its components `tensorCompCommShiftIso'` are the inverses of the sign-free comparison (M ⊗_A N)[n] ≅ M[n] ⊗_A N of Tag 0FQN, and naturality and the zero- and sum-shift laws are verified on pure tensors.

## Main results

- Tensoring followed by the quotient identifies homotopic maps (`tensorComp_quotient_respects_homotopy`), so `tensorHomotopyLift` presents the functor on homotopy categories as a quotient lift. `tensorHomotopyLiftIso` identifies it with `tensorHomotopyFunctor N`, the tensor functor of Tag 09LM on homotopy categories. The lift has the shift-commutation instance `tensorHomotopyLiftCommShift`; `tensorHomotopyCommShift` transports it to `tensorHomotopyFunctor N`.
- `tensorHomotopyLift_isTriangulated` shows that the quotient lift preserves distinguished triangles for the pretriangulated structure `DifferentialGradedModule.instPretriangulatedHomotopyCategory'` defined by admissible short exact sequences, which is not a global instance and is made a local instance in this file. The triangulated instance is on the lift only; the module docstring states it for `tensorHomotopyFunctor` itself, which this file does not prove.

## Proof

The DG functor acts on homogeneous maps even when they do not commute with differentials. It therefore transports the graded splittings of an admissible short exact sequence. The splitting and decomposition identities imply admissibility of the tensored sequence. The connecting map is treated as a degree-one homogeneous map, expressed using the graded section and retraction and the middle differential. Compatibility with the Hom differential and the sign-free shift iso identifies its image with the connecting map of the new sequence. Thus the associated triangle goes to the corresponding triangle up to isomorphism, and every distinguished triangle is isomorphic to one arising this way.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.1.2 | `tensorCompFunctorCommShift'` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorTriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 37 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.tensorGradedHom_pure`, `DifferentialGraded.Bimodule.tensorHomotopyFunctor_isTriangulated'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

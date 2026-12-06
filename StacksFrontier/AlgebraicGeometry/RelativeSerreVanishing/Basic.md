# Relative Serre vanishing from eventual acyclicity of powers

Module `StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper morphism to an affine locally Noetherian base and an ample invertible module M on the source, `exists_isZero_hgroup_tensorPowTwist` gives, for each coherent sheaf and each degree p > 0, a bound beyond which the p-th cohomology of the sheaf tensored by the powers of M vanishes, assuming eventual vanishing in all positive degrees for the powers of M alone.

The proof chooses a short exact sequence with a coherent kernel and a middle term built out of finitely many powers of M that surjects onto the given coherent sheaf. Tensoring by powers of M preserves exactness. Eventual acyclicity of the middle term then gives dimension shifting to the kernel; a uniform upper cohomology bound, obtained from the vanishing of higher direct images above a fixed degree and the Leray comparison over the affine base, terminates the argument.

For a proper morphism to any base, `exists_isClosedImmersion_projectiveSpaceOver_of_isAmple` gives closed immersions over the base into projective space realizing sufficiently high powers of M as the pullback of 𝒪(1). The predicate `TwistAcyclicityOverAffineBase` asks for the eventual vanishing for the powers alone, for every proper morphism to an affine locally Noetherian base; from it `absoluteVanishingOverAffineBase_of_twistAcyclicity` and `vanishingOverAffineBase_of_twistAcyclicity` derive the vanishing predicates `AbsoluteVanishingOverAffineBase` and `VanishingOverAffineBase` of the relative ample-twist vanishing file. The predicate is not proved here, and the module docstring's announced direct-image vanishing conclusion is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 3.6 | `isCoherent_tensorPowModule` | more general |
| SGA | 7 XI 1.0 | `twistFunctor` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSerreVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 15 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeSerreVanishing.exists_isZero_rightDerivedPlus_pushforward_tensorPowModule_of_twistAcyclicity`, `Stacks.AlgebraicGeometry.RelativeSerreVanishing.twistFunctor_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.

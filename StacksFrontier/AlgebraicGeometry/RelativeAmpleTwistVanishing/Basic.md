# Reducing relative Serre vanishing to an affine-base assertion

Module `StacksFrontier.AlgebraicGeometry.RelativeAmpleTwistVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`restrictTensorPowTwistIso` compares restricting a twist F ⊗ Lⁿ to an open with twisting the corresponding restrictions. `isQuasicoherent_tensorPowTwist` gives quasi-coherence of such twists when F is coherent and L invertible.

`VanishingOverAffineBase` is the input asserting eventual vanishing in each fixed positive higher-direct-image degree for coherent sheaves twisted by an ample invertible module on a proper scheme over an affine locally Noetherian base. From it, `exists_isZero_rightDerivedPlus_pushforward_tensorPowModule` proves the conclusion of Tag 02O1: for proper f onto a Noetherian base, coherent F and relatively ample invertible L, a single threshold gives vanishing of all positive higher direct images of F ⊗ Lⁿ. A degree N depending only on f, above which all higher direct images of quasi-coherent modules vanish (Tag 01XJ), reduces to finitely many degrees, and a finite affine cover of the base reduces to finitely many tests. Relative ampleness gives absolute ampleness on the preimages used for those tests, and higher direct images commute with restriction.

`vanishingOverAffineBase_of_absolute` derives the input from `AbsoluteVanishingOverAffineBase`, the corresponding eventual vanishing of absolute sheaf cohomology Hᵖ(T, G ⊗ Mⁿ) over an affine base. It uses the comparison with sections of the higher direct image and the fact that sections detect a zero quasi-coherent sheaf over an affine scheme. The absolute assertion is itself an input, not a theorem here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmpleTwistVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeAmpleTwistVanishing.exists_isZero_rightDerivedPlus_pushforward_tensorPowModule_of_absolute`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

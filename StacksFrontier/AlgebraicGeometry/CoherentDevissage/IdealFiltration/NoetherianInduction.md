# Finite ideal filtrations on a Noetherian scheme

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealFiltration.NoetherianInduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_filtration_by_integral_ideal_pushforwards` (Tag 01YF): let X be a Noetherian scheme and F a coherent `𝒪_X`-module. There are n and a monotone chain `G : Fin (n + 1) → Subobject F` with `G 0 = ⊥` and `G (Fin.last n) = ⊤`, with coherent terms, such that each successive quotient is isomorphic to `i_* I` for a closed immersion `i : Z ⟶ X` with Z integral and a nonzero coherent ideal I of `𝒪_Z`.

`hasIdealFiltration`: hence every coherent module on a Noetherian scheme satisfies `HasIdealFiltration`, the form used by the dévissage criterion of Tag 01YG.

`supp_subset_of_mono`: a monomorphism of `𝒪_X`-modules does not enlarge the support, since it is injective on stalks.

Proof of the main theorem, by well-founded induction on the closed support T of F:

- If T is empty, F is zero and has the filtration of length zero.
- If T is not irreducible, it is the union of two proper closed pieces; a short exact sequence of coherent modules with outer terms supported in those pieces (Tag 01YD) lets the two filtrations given by induction be concatenated.
- If T is irreducible, let i be the reduced induced closed subscheme on T, which is integral, and J its defining ideal; J is coherent. Some power of J kills F (Tag 01Y9). The subsheaves of F killed by the powers of J are the kernels of iterated actions `F ⟶ SheafHom(J, …)`; they are coherent and form an increasing chain from 0 to F whose successive quotients are killed by J. A module killed by J has its stalk at the generic point killed by the maximal ideal, so the inductive step `integralFiltrationData_of_generic_annihilation` filters it, using the induction hypothesis on proper closed subsets. Concatenating gives the filtration of F.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YF](https://stacks.math.columbia.edu/tag/01YF) | `exists_filtration_by_integral_ideal_pushforwards` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/NoetherianInduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

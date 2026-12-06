# Local null homotopy of a map out of a strictly perfect complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.LocalNullHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space with all universes equal, and α : E → F a map of ℤ-indexed complexes of 𝒪_X-modules. Restriction to an open U means here the functor `overFunctor` to modules over the slice sheaf of rings `(structureSheafOfRings X).over U`, applied degreewise (`restr X U`).

## Main results

- `exists_local_homotopy_zero_of_isZero_homology` (Tag 08C7): if E is strictly perfect, Eⁱ = 0 for i < a and Hⁱ(F) = 0 for i ≥ a, then every point x of X has an open neighbourhood U over which the restriction of α is null-homotopic.
- `exists_local_factor_d`, the inductive step, over an arbitrary sheaf of rings R on a site with pullbacks (with sheafification and `WEqualsLocallyBijective` on every slice, modules in the ring universe): let A be a retract of a free module on a finite type over `R.over Y`, G a complex exact in degree m, and β : A → Gᵐ with β ≫ d = 0. Then along every arrow g of some covering sieve of Y, β becomes h ≫ d for some h into G^{m−1} after change of base along g.
- `exactAt_map_overFunctor`: on a site with binary products, with sheafification and `WEqualsLocallyBijective` on J itself as well as on every slice, restriction to a slice preserves exactness in a given degree.
- `exists_retract_free_of_isDirectSummand`: the restriction of a direct summand of a finite free 𝒪_X-module is a retract of a free module on `ULift (Fin n)`, using `finiteFreeIsoFree`, the isomorphism of 𝒪_X^{⊕n} with that free module.
- `exists_upper_bound` and `exists_lower_bound`: a strictly perfect complex vanishes in all large and in all small degrees.

## Proof

`HasNullHomotopyAbove α U n` says that over U some null-homotopic map agrees with α in every degree above n. It holds above an upper bound b of E with the zero map (`base`). `step` passes from degree m to m − 1 after shrinking U: the difference of α and the comparison map in degree m is a cocycle, so `exists_local_factor_d` writes it as h ≫ d over a smaller neighbourhood, and the null-homotopic map built from h is added. `main` iterates this; once b − k < a, the comparison map equals α because E vanishes below a.

The module docstring also lists a separate statement for an acyclic target, which the file does not contain.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 1.3 | `exists_local_factor_d` | more general |
| SGA | 6 I 4.1 | `exists_local_homotopy_zero_of_isZero_homology` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/LocalNullHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.LocalNullHomotopy.exists_local_homotopy_zero_of_acyclic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.

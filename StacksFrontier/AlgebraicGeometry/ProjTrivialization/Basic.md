# Trivializing twists on a standard open

Module `StacksFrontier.AlgebraicGeometry.ProjTrivialization.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X = Proj(S) for an ℕ-graded commutative ring S. A homogeneous element f of degree d trivializes 𝒪ₓ(nd) on D₊(f) for every integer n.

On any open W contained in D₊(f), `trivializingSection` is fⁿ, represented by the fraction with numerator f raised to max(n, 0) and denominator f raised to max(−n, 0). The map `trivializingHom` multiplies by this section. The lemma `bijective_trivializingHom` shows it is bijective, and `trivializingEquiv` packages it as a linear equivalence over the structure ring on W. These equivalences induce `twistingSheafOverBasicOpenIsoUnit`, an isomorphism from the restricted twist to the restricted structure sheaf.

The proof divides local homogeneous fractions by fⁿ. The resulting numerators and denominators have equal degree, so the pointwise quotients are sections of the structure sheaf. Multiplication by fⁿ commutes with restriction, which lets the sectionwise equivalences assemble into the sheaf isomorphism.

Restriction is `SheafOfModules.over` on the site of opens contained in D₊(f). The twist index is a multiple of d, and the isomorphism is over this single standard open. The module docstring also announces the invertibility of the restricted twist; that statement is not in the file.

References are Stacks Project Tag 01MS, Tag 01MN and Tag 01M6.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.5.7 | `twistingSheafOverBasicOpenIsoUnit` |  |
| EGA | II 3.2.5 | `twistingSheafOverBasicOpenIsoUnit` | O(nd)\|X_f ≅ O\|X_f |
| EGA | II 2.6.4 | `twistingSheafOverBasicOpenIsoUnit` | (f) |
| EGA | II 8.14.7 | `twistingSheafOverBasicOpenIsoUnit` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTrivialization/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 25 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTrivialization.isInvertible_twistingSheafOverBasicOpen`, `Stacks.AlgebraicGeometry.ProjTrivialization.proj_basicOpen_eq`, `Stacks.AlgebraicGeometry.ProjTrivialization.ringCatSheaf_eq`, `Stacks.AlgebraicGeometry.ProjTrivialization.trivializingHom_apply`, `Stacks.AlgebraicGeometry.ProjTrivialization.twistingSheafOver_obj_carrier`, `Stacks.AlgebraicGeometry.ProjTrivialization.unitOver_obj_carrier`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.

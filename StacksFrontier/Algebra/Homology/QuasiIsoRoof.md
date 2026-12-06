# Roofs of quasi-isomorphisms

Module `StacksFrontier.Algebra.Homology.QuasiIsoRoof`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integer-indexed cochain complexes `K,L` in an abelian category, `CochainComplex.QuasiIsoRoof K L` is the proposition that there exist quasi-isomorphisms `K ⟶ G ⟵ L` into a common complex. It uses a left fraction whose numerator is also a quasi-isomorphism and does not require choosing a derived category.

A quasi-isomorphism gives such a roof by using the identity on its target (`of_quasiIso`). A roof can be reversed (`symm`) or precomposed with a quasi-isomorphism on either leg (`precomp`, `precomp_right`, `precomp_right_iso`). An additive functor between abelian categories preserving homology carries roofs to roofs (`map`).

With an instance of `HasDerivedCategory`, `quasiIsoRoof_iff_nonempty_iso` identifies the proposition with the existence of an isomorphism `Q(K) ≅ Q(L)`. In one direction both legs become invertible. Conversely, writing the derived isomorphism as a left fraction gives a quasi-isomorphism as the denominator; its numerator maps to an isomorphism under `Q`, hence is a quasi-isomorphism as well.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/QuasiIsoRoof.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.QuasiIsoRoof.of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

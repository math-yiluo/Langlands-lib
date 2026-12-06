# Global factorization of a second blowup centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.SecondCentreFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a quasi-compact, quasi-separated scheme `S`, let `I` be a finite-type ideal sheaf and `K` a finite-type ideal sheaf on its blowup `Stacks.Blowup.blowUp I`. The theorem `exists_factorization` produces a positive `d` and a finite-type ideal sheaf `J ≤ Iᵈ` on `S`. Its pullback is `Eᵈ K`, where `E` is the exceptional ideal of the first blowup, and its support lies in the union of the support of `I` and the image of the support of `K`.

Use a finite affine cover of the base and, on each open, charts given by generators of the centre. The chartwise factorization holds in every sufficiently high degree, so one degree works for the entire finite cover. The local generators belong to the intersection of `Iᵈ` and the ideal obtained by mapping `Eᵈ K` to the base: membership is checked after pullback to the covering charts. Each such generator is contained in a finite-type subideal of that intersection, using finite-type approximation over the quasi-compact, quasi-separated base. The finite supremum of these subideals is the required ideal: its pullback lies in `Eᵈ K` by the adjunction between pullback and direct image, and on each covering chart its ideal contains the chart ideal of `Eᵈ K`, because the local generators lie in the supremum. The support clause is `supportSet_subset_of_comap_eq`: off the support of `I` the blowup morphism is an isomorphism, so a point of the support of `J` there has a preimage, which must lie in the support of `K`.

`exists_factorization_blowUp` transports the result to `AlgebraicGeometry.blowUp` using the comparison of blowup models. For finitely presented first and second centres, it gives the same factorization and states the support control as agreement of stalks of `J` and `Iᵈ` off the indicated union. At such points both stalk ideals are the unit ideal.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/SecondCentreFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# A free comparison map over an affine neighbourhood of the base

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeMapOnAffineChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let q : Z → T be affine, flat and locally of finite presentation with irreducible fibres. Let M be finite-type quasi-coherent and locally finite free on an open V that surjects onto T. For each t in T, `exists_affineOpen_freeMap_isIso_surjective` finds an affine neighbourhood A of t, a map from a finite direct sum of structure modules to M on q⁻¹A, and an open of q⁻¹A that surjects onto A on which the map is invertible.

The proof starts at the generic point z of the fibre over t, which lies in V because V surjects onto T and the fibre is irreducible; there M has a finite free stalk and is of finite presentation nearby. On an affine open A₀ ∋ t with affine preimage, an imported result gives a map α₀ from a finite free module to M that is invertible after passing to the residue field at z; Nakayama makes it invertible on the stalk at z and then on an open neighbourhood W₁ of z. Since q is flat and locally of finite presentation it is open, so the base can be shrunk inside A₀ to an affine A ∋ t over which the image of W₁ still surjects, and α₀ is transported along the inclusion of q⁻¹A in q⁻¹A₀ (the private lemma `exists_freeMap_pullback`). The result does not assert that the map is invertible everywhere on q⁻¹A.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeMapOnAffineChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

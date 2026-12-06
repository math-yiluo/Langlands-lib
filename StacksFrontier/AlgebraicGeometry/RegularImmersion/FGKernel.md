# Finite generation of a principal annihilator

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.FGKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely presented algebra A → B and an element h of B, flatness of B / hB over A forces the annihilator of h in B to be finitely generated.

`fg_ker_lsmul_of_flat_quotient` proves this for commutative rings, with A and B allowed in different universes. Its conclusion is finite generation as a B-module of the kernel of multiplication by h.

The base-change lemma `fg_ker_lsmul_of_isPushout` takes B to be the pushout of B₂ and A over A₂. It assumes the kernel of multiplication by h₂ in B₂ is finitely generated and takes an A₂-linear surjection to a flat A₂-module with kernel h₂B₂. The proof shows that the images of the original generators span the kernel of multiplication by the image of h₂ in B. The lemma `flat_quotient_localization` also shows that base flatness of B / I persists after localization at any prime of B.

The pushout argument factors multiplication through its image. Flatness of the cokernel preserves the inclusion of that image after tensoring, and right exactness supplies generators of the resulting kernel. For the main theorem, a finite-type model over ℤ supplies a noetherian stage, and flatness of the quotient descends to a sufficiently large stage before the pushout lemma is applied.

The finite-generation theorem concerns a principal multiplication kernel and has no noetherianity hypothesis on either input ring.

References include Tag 062Y, Tag 02JO, Tag 00R1.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.3.9.1 | `fg_ker_lsmul_of_flat_quotient` | (h), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/FGKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

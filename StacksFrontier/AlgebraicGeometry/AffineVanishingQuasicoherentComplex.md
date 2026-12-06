# Derived global sections on affine schemes and quasi-coherent complexes

Module `StacksFrontier.AlgebraicGeometry.AffineVanishingQuasicoherentComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On `Spec R`, `quasiIso_globalSectionsOver_map_tilde` starts with an arbitrary integer-indexed complex `M` of `R`-modules. If `s : M̃ ⟶ I` is a quasi-isomorphism to a K-injective complex, termwise global sections sends `s` to a quasi-isomorphism. Here `M̃` is obtained by applying the functor associating a quasi-coherent sheaf to a module in every degree. In particular, no boundedness of `M` is required.

The proof compares the derived global sections of `M̃` in each degree `i` to those of the sheafified truncation `(τ≥i M)̃`. The relevant maps on degree-`i` cohomology are invertible by the truncation calculations of Tag 08D4. On the truncated complex ordinary global sections compute derived ones by bounded-below acyclicity. The ordinary global sections of the map to the sheafified truncation identify with the original truncation map, because taking sections of the associated sheaf recovers the module. Naturality of the derived-functor unit then gives the result in each degree, and the K-injective comparison converts it back to the claim about complexes.

## Detecting acyclicity

`isZero_homology_of_isZero_homology_globalSectionsOver` starts instead with any complex `K` whose cohomology sheaves are quasi-coherent, and a quasi-isomorphism `K ⟶ I` to a K-injective complex. If the global sections complex of `I` is acyclic, each cohomology sheaf of `K` is zero. In degree `i`, truncating above and below isolates the single cohomology sheaf in degree `i` without changing that degree of derived sections. This sheaf corresponds to a module, and its global sections identify with that module; the assumed vanishing makes the module zero. This gives the zero-detection input of Tag 09J1, not itself a categorical equivalence.

The file also supplies comparisons of homology isomorphisms with degreewise quasi-isomorphisms after localization, and a criterion detecting zero objects by all homology functors. The two main statements are expressed using complexes and do not require a derived-category model in their signatures.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineVanishingQuasicoherentComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

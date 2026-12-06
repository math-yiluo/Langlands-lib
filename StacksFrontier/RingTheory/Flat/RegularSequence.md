# Flatness from weakly regular images of local parameters

Module `StacksFrontier.RingTheory.Flat.RegularSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R → S be a local homomorphism from a regular local ring to a Noetherian local ring, and M a finite S-module. The theorem `Module.Flat.of_ofList_eq_maximalIdeal_of_isWeaklyRegular_map` proves R-flatness of M if the images of a regular system of parameters of R form a weakly M-regular sequence. The parameter list is required to generate the maximal ideal and to have length equal to its minimal number of generators. Taking M = S gives flatness of the local map.

The proof in `Stacks.Flatness.RegularParameters.solution` uses an induction for any generating list with weakly regular images; the minimal-length hypothesis of the public statement is not used. The empty list makes R a field. For the first element x of a nonempty list, `ofList_map_mk_eq_maximalIdeal` gives the generating list after quotienting by x. The image of x acts injectively on M, which gives injectivity of xR ⊗ᵣ M → R ⊗ᵣ M by `rTensor_subtype_span_singleton_injective_of_isSMulRegular`. The principal-ideal criterion then lifts flatness from the quotient.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07DY](https://stacks.math.columbia.edu/tag/07DY) | `Module.Flat.of_ofList_eq_maximalIdeal_of_isWeaklyRegular_map` | Stated for a finite `S`-module `M` in place of `S` itself, the source's statement being the case `M = S`; a regular system of parameters is a list generating the maximal ideal whose length is its minimal number of generators; and the source's regular sequence is weakened to `RingTheory.Sequence.IsWeaklyRegular`, its nonvanishing clause being replaced by `IsLocalHom`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/RegularSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

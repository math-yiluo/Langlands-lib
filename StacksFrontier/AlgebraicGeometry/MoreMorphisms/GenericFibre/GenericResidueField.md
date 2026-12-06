# Generic residue fields and geometrically irreducible fibres

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `geometricallyIrreducibleAfterShrinking`: let f : X → Y be quasi-compact and locally of finite type, with Y irreducible and η a generic point of Y. If X_η is geometrically irreducible over κ(η), some nonempty open V ⊆ Y has geometrically irreducible fibres. The theorem applies the reduction to the domain-base case using the tensor-domain result below. Geometric reducedness is not a hypothesis of this final theorem.
- `genericResidueFieldIsDomainTensor`: take a domain R and a quasi-compact, locally finite type map f : X → Spec R with X integral. Suppose the generic point ξ of X lies over η, the generic point of Spec R, and the generic fibre is geometrically irreducible and geometrically reduced. Then κ(ξ) ⊗_{κ(η)} κ(η)̄ is a domain, with the algebra structure from the residue-field map of f.
- `fiberι_genericPoint_fiber` identifies the generic point of an irreducible generic fibre with ξ under inclusion, provided X is irreducible and ξ lies over η. The closure of its image contains ξ, so the image is generic. The induced `genericFiberResidueFieldMap` is an isomorphism, by the preimmersion property of the fibre inclusion, and `residueFieldMapOfEq_comp_genericFiberResidueFieldMap` proves compatibility over κ(η) by checking the two maps on R.
- `geometricallyReduced_residueField_genericPoint` gives geometric reducedness of the generic residue field of a geometrically reduced integral scheme over a field: apply the stalk criterion and transport across the generic residue isomorphism. Together with geometric irreducibility of the fibre's function field this supplies the domain after base change, which is transported to κ(ξ).
- `fromSpecResidueField_eq_specMap` identifies Spec κ(x) → Spec R with the spectrum of R → κ(x) for any point x of Spec R, using the comparison with the residue field of its prime ideal.

The module docstring also lists the domain-base form of Tag 0559 as a result of this file; the file does not hold it.

References used in the tensor-domain argument: [Stacks Project, Tag 054Q](https://stacks.math.columbia.edu/tag/054Q), [Tag 035W](https://stacks.math.columbia.edu/tag/035W), and [Tag 05DY](https://stacks.math.columbia.edu/tag/05DY).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0559](https://stacks.math.columbia.edu/tag/0559) | `geometricallyIrreducibleAfterShrinking` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GenericResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.geometricallyIrreducibleAfterShrinkingOverDomain`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# Spreading geometric irreducibility from the generic function field

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.DomainBaseDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over the spectrum of a domain, the file spreads geometric irreducibility from the generic fibre using a hypersurface model of the function field. The model construction requires the function field to remain a domain after a specified scalar extension.

`AlgebraicGeometry.exists_open_geometricallyIrreducible_of_isDomain_tensor` takes f from an integral scheme X to Spec R for a domain R, with f locally of finite type and quasi-compact. It assumes that the generic points correspond and that the generic fibre is geometrically irreducible. Write K for the fraction field of R and L for the residue field at the generic point of X. The hypothesis `hdom` says that L tensored over K with an algebraic closure of K is a domain. The conclusion is a nonempty open of Spec R over which f is geometrically irreducible.

The proof obtains essential finite type of L over K from f, and geometric reducedness of L over K from `hdom`. The polynomial model is descended to a localization of R at a single nonzero element. Evaluation at the field generators yields the fraction-field identification and its compatibility with the original map, so the principal-open model theorem applies.

`GenericResidueFieldIsDomainTensor` is the statement that, for every such f over a domain with corresponding generic points, a geometrically irreducible and geometrically reduced generic fibre gives the tensor-domain condition. Taking it as hypothesis `H`, `geometricallyIrreducibleAfterShrinkingOverDomain_of_isDomainTensor` proves `GeometricallyIrreducibleAfterShrinkingOverDomain`: an integral X, flat, of finite presentation, locally of finite type and quasi-compact over Spec R for a domain R, with geometrically irreducible and geometrically reduced generic fibre, is geometrically irreducible over a nonempty open of Spec R. The correspondence of generic points comes from the geometrically irreducible generic fibre. `geometricallyIrreducibleAfterShrinking_of_isDomainTensor` then gives `GeometricallyIrreducibleAfterShrinking`, the statement of Tag 0559 for f locally of finite type and quasi-compact over an irreducible base, through Step A. The file does not prove `H`.

The constructions implement Steps B through F of the first proof of Tag 0559, conditional on that field-theoretic input.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/DomainBaseDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

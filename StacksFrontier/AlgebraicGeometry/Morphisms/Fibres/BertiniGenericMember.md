# The universal divisor and its parameter space

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGenericMember`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `isPullback_subschemeι_comap` identifies the closed subscheme cut out by a pulled-back ideal with the pullback of the original closed subscheme, using `comapIso`. The definitions `parameterBase`, `parameterBaseMap`, `universalDivisorScheme`, and `universalFamily` place the universal divisor over the affine space of coefficients. The parameter map inherits local finite type and quasi-compactness separately by base change; the universal family inherits them by composition with a closed immersion. The parameter space is Noetherian and irreducible over a field. Its universal divisor has Noetherian underlying space (`noetherianSpace_universalDivisorScheme`) when the ambient scheme over the field is locally of finite type and quasi-compact.

For coefficients over a field extension K, `isPullback_fibreParameterMap` presents the base-changed scheme `X_K` as the pullback of the parameter map along the corresponding `Spec K`-point. Agreement on the base and on the polynomial coordinates gives the result by pasting pullback squares. The lemma `coordinates_injective` proves uniqueness of coefficient tuples via the base-changed basis. The passage from the generic member to general members that the module docstring announces (geometric irreducibility of general members from that of the generic fibre) is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniGenericMember.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 19 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.exists_isPullback_specializedDivisor`, `Stacks.Bertini.FamilyDivisors.exists_isPullback_universalFamily`, `Stacks.Bertini.FamilyDivisors.forGeneral_geometricallyIrreducible_of_genericFibre`, `Stacks.Bertini.irreducibleSpace_of_geometricallyIrreducible_restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

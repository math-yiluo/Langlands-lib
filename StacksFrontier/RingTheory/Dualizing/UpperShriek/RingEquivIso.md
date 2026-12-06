# Derived change of rings under ring isomorphisms

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.RingEquivIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring homomorphism, `derivedRestrictionRingEquivIso` shows that derived restriction commutes with simultaneous changes of the source and target rings by ring isomorphisms. Transport is by the corresponding equivalences of module categories on derived categories, allowing the transported rings to be in a larger universe.

By uniqueness of adjoints, `derivedHomRingEquivIso` and `derivedExtensionRingEquivIso` give the corresponding transport comparisons for derived Hom and derived extension of scalars. `derivedExtensionCompIso` likewise identifies two successive derived extensions with a derived extension along the composite. The statements for extension of scalars accept models equipped with their left derived universal properties.

The module docstring also lists a transport of derived extension of scalars along an isomorphism of the target alone; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/RingEquivIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedRingEquivIso.derivedExtensionRingEquivIsoRight`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

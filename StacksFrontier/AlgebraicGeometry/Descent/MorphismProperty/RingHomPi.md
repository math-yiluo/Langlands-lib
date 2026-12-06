# Faithful flatness of a product of flat ring maps

Module `StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.RingHomPi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite family of flat maps R → Sᵢ of commutative rings, suppose every prime of R is the inverse image of a prime of some Sᵢ. Then `RingHom.FaithfullyFlat.pi` makes R → ∏ᵢ Sᵢ faithfully flat. The finite product is the finite direct sum as an R-module, hence flat. A preimage prime in Sᵢ gives a prime of the product by the projection, proving surjectivity on spectra. Finiteness is used for the flatness of the product. The rings Sᵢ lie in the universe of R. The module docstring also announces that a finite product of maps of finite presentation is of finite presentation; the file does not contain this.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/MorphismProperty/RingHomPi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `RingHom.FinitePresentation.pi`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# The spectrum of an integrally closed domain is normal

Module `StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.AffineColimitReflexivePower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isNormal_spec` gives normality of the spectrum of an integrally closed domain, with the ring given as an object of the category of commutative rings. It is the imported `isNormal_spec_of_isIntegrallyClosed` for the underlying type, restated so that instance search can use it; the file makes it a local instance. The result requires neither a Noetherian hypothesis nor a choice of reflexive module. The cocone of global sections of reflexive powers on an affine scheme and its colimit property, the part of Tag 0EBN that the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/AffineColimitReflexivePower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.gammaReflexivePowerCocone`, `AlgebraicGeometry.isColimitGammaReflexivePowerCocone`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

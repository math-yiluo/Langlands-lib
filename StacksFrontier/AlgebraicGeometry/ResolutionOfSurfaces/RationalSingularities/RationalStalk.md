# Rational singularities at closed stalks of normal modifications

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.RationalStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a two-dimensional Noetherian local normal domain define a rational singularity. At a nongeneric closed point of a normal modification of its spectrum, the local ring again defines a rational singularity (`definesRationalSingularity_stalk_of_isModification`, [Stacks, Tag 0BG0] in its local-ring form).

To check this, take a normal modification of the local spectrum and spread it out over the original scheme; the punctured-spectrum comparison gives the finite-presentation and isomorphism-away data for gluing. The spread-out modification is normal and is a modification over the original base, so rationality gives vanishing of its first structure-sheaf cohomology. The spread-out vanishing comparison then transfers this to the modification of the local spectrum.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/RationalStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# Strictly perfect complexes from finite projective modules on an affine scheme

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.AffineFiniteProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring and M ↦ M^~ the functor `tilde.functor R` from R-modules to 𝒪_{Spec R}-modules (module universe equal to ring universe).

`isDirectSummandOfFiniteFree_tilde_of_projective`: for a finite projective R-module N, N^~ is a direct summand of a finite free 𝒪_{Spec R}-module. A finite projective module is a retract of some Rⁿ (Tag 00NX); applying M ↦ M^~ to the retraction and identifying (Rⁿ)^~ with the finite free module gives the claim.

`isStrictlyPerfect_tildeComplex_of_projective` (Tag 08C4 on Spec R): a ℤ-indexed complex E of R-modules with only finitely many nonzero terms, each finite projective, gives a strictly perfect complex E^~ of 𝒪_{Spec R}-modules. Boundedness passes through M ↦ M^~ because it preserves zero objects.

These generalize the free case to finite projective terms. The module docstring also announces a transport of the complex along an isomorphism of ringed spaces Spec R ≅ Y; the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/AffineFiniteProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AffineTilde.isStrictlyPerfect_transportTildeComplex`, `Stacks.AffineTilde.transportTildeComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

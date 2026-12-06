# Stalk lemmas for sheaves of modules on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPullbackLeftExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `AlgebraicGeometry.SheafOfModules.mono_of_stalk_mono`: let O be a sheaf of rings on a topological space X. A morphism g of sheaves of O-modules whose stalk maps g_x are monomorphisms for every x is a monomorphism. The proof passes to the underlying sheaves of abelian groups, where this is `TopCat.Presheaf.mono_iff_stalk_mono`.
- `CategoryTheory.Functor.preservesMonomorphisms_of_preservesFiniteLimits`: a functor that preserves finite limits preserves monomorphisms.
- For a ringed space X (all universes equal) and a point x, `Stacks.RingedSpace.ringStalkCommIso X x` identifies the stalk at x of `structureSheafRing X`, the structure sheaf as a sheaf of rings, with the stalk 𝒪_{X,x} of the presheaf of commutative rings; `ringStalkCommIso_germ` says that it sends germs to germs.
- `stalkRingMap_comp_ringStalkCommIso`: for a morphism f : X → Y of ringed spaces, under these identifications the germ map `stalkRingMap f x` : 𝒪_{Y,f(x)} → 𝒪_{X,x} is Mathlib's stalk map of f at x. Both send the germ of r to the germ of f^♯(r).

The module docstring describes the exactness of the pullback of sheaves of modules along a morphism whose germ maps are invertible, its case of an inverse-image ringed space, and an obligation of Tag 0AEF part (2); none of these is in the file, which holds only the lemmas above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPullbackLeftExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 5 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

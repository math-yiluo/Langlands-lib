# The canonical derived functor of restricting and pushing forward

Module `StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.RestrictedPushforwardComposite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces and i : U → X an open immersion (one universe throughout, unbounded derived categories). `canonicalRestrictedPushforwardIso` takes any right derived functor Ri of the pullback i^* and any right derived functor Rg of the direct image (i ≫ f)_*, each given with its comparison map and an `IsRightDerivedFunctor` instance for the quasi-isomorphisms of the homotopy category. It gives an isomorphism of functors D(𝒪_X) → D(𝒪_Y) from `canonicalRightDerived (restrictedPushforwardAlong f i)`, the canonical right derived functor of i^* ⋙ (i ≫ f)_*, to Ri ⋙ Rg.

The composite Ri ⋙ Rg is a right derived functor of the composite, because i^* carries K-injective complexes to K-injective complexes (Tag 08BS); the isomorphism is then the uniqueness of right derived functors. The factorization identifies the vertices of the relative Mayer–Vietoris triangle (Tag 08HZ) that are built from i^* ⋙ (i ≫ f)_* with derived direct images of restrictions; the file cites Tag 08FE for the same argument and attaches no tag to the isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/RestrictedPushforwardComposite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

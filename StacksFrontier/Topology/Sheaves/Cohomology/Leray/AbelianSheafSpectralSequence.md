# Direct image of abelian sheaves and injective objects

Module `StacksFrontier.Topology.Sheaves.Cohomology.Leray.AbelianSheafSpectralSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space X, `Stacks.Cohomology.Leray.AbelianSheaf X` is the category of sheaves of abelian groups on X (for the open-cover topology), and `sectionsFunctor X U` is the functor Γ(U, -) of sections over an open U, additive by `sectionsFunctor_additive`.

For a continuous map f : X → Y, `pushforward f` is the direct image f_*, with (f_*F)(V) = F(f⁻¹V), and `inverseImage f` is the inverse image f⁻¹, defined as Mathlib's sheaf pullback along the functor of preimages of opens. `inverseImagePushforwardAdjunction` is the adjunction f⁻¹ ⊣ f_*, and `preservesFiniteLimits_inverseImage` shows that f⁻¹ is left exact. Hence `pushforward_preservesInjectiveObjects`: f_* carries injective sheaves to injective sheaves, since it is right adjoint to a functor preserving monomorphisms.

`rightAcyclic_of_injective`: for an additive functor F between abelian categories with derived categories, the source having enough injectives, every injective object I is right acyclic for F in the library's sense (`stacksRightAcyclic`: the canonical map from F(I[0]) to RF(I[0]) is an isomorphism).

The module docstring describes the Leray spectral sequence H^p(Y, R^q f_* K) ⇒ H^{p+q}(X, K) (Tag 015N) and the five-term exact sequence of a first-quadrant spectral sequence; the file contains neither. The docstring also cites Tags 01F2, 01EX and 01EZ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Leray/AbelianSheafSpectralSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 9 are kept. The 31 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

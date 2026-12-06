# The natural comparison for a composite pullback

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.CanonicalAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For morphisms of schemes `q : W ⟶ Z`, `g : Z ⟶ X`, `pi : W ⟶ X` with `hpi : q ≫ g = pi` and a module `F` on `X`, `canHom q g pi hpi F : q^*(g^*F) ⟶ pi^*F` is `Scheme.Modules.pullbackComp` followed by `Scheme.Modules.pullbackCongr hpi`; its docstring calls it the morphism in which Tag 01ZR (2) is stated. It is an isomorphism (`isIso_canHom`) and natural in `F` (`canHom_naturality`, with its `_assoc` form), both by the corresponding properties of the two isomorphisms.

The module docstring announces the base-change comparisons on global sections and their coherence over affine schemes; the file holds none of them, and the variables of its section `Coh` are unused.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 4 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

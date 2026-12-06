# Pullback of flat modules and sequences with flat quotient

Module `StacksFrontier.CategoryTheory.Sites.Modules.FlatMorphisms.PullbackPreservesFlatness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : RingedToposSiteHom X Y` be a morphism of ringed topoi (at universes `u, u, u`) presented by a continuous functor `f.u` of sites, with the sheafification and `HasSheafCompose` instances of the `variable` blocks.

## Main results

- `restrictScalarsIsoExtendScalars`: for an isomorphism `e : O₁ ≅ O₂` of sheaves of commutative rings, restriction of scalars along `e.inv` is isomorphic to extension of scalars along `e.hom` (both are left adjoint to restriction along `e.hom`).
- `isFlat_restrictScalarsEquivalenceOfIso`: flatness of a sheaf of modules is preserved by this transport, by the previous isomorphism and flatness of extension of scalars (Tag 05V4).
- `isFlat_inverseImageModules`: along any morphism of topoi `φ` between the sheaf topoi, the inverse image of a flat `O_Y`-module is flat over the inverse image of `O_Y`.
- `isFlat_pullbackTopos_auxHomG`: if `f.u` is a morphism of sites, the geometric factor `g^*` of `f^* ≅ g^* ⋙ h^*` takes flat modules to flat modules; it is identified with the inverse image of modules followed by transport along the comparison of the two inverse images of the structure sheaf.
- `pullbackPreservesIsFlat`: Tag 05VD for the abstract module pullback `f.pullbackTopos`: if `f.u` is a morphism of sites, the pullback of a flat module is flat. It is the previous result followed by the change-of-rings factor `h^*`.
- `pullbackPreservesIsFlatUniv`: the same, quantified over all such morphisms at universe `u`.
- `pullbackPreservesShortExact`: Tag 0G6R: if `f.u` is a morphism of sites, the pullback of a short exact sequence of sheaves of modules whose third term is flat is short exact; it is obtained from `pullbackPreservesIsFlatUniv` by a reduction proved in another file.

## Watch for

No flatness of `f` itself is assumed, and the file does not assert preservation of all short exact sequences.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 1.7.1 | `isFlat_inverseImageModules` | special case |
| SGA | 4 VI 8.6.4 | `isFlat_inverseImageModules` | special case |
| SGA | 4 V 1.7.1 | `isFlat_pullbackTopos_auxHomG` | Case A′ = u⁻¹A |
| SGA | 4 V 8.2.9 | `isFlat_pullbackTopos_auxHomG` | special case |
| SGA | 4 VI 8.6.4 | `isFlat_pullbackTopos_auxHomG` | special case |
| SGA | 4 VI 8.6.4 | `pullbackPreservesIsFlatUniv` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/PullbackPreservesFlatness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.

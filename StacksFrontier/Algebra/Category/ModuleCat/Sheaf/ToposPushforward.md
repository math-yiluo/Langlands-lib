# Direct images of sheaves of modules and the ring unit

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of topoi `f`, the direct-image functor preserves finite products because it is right adjoint to the inverse image. The file installs this instance (`MorphismOfTopoi.preservesFiniteProductsPushforward`) and the finite-limit preservation instance for the inverse image (`MorphismOfTopoi.preservesFiniteLimitsInverseImage`).

## Main definitions and results

- `pushforwardRingSheaf` transports a sheaf of rings `O` along `f_*`; its underlying sheaf of sets is the direct image of the underlying sheaf of `O`. The construction transports ring operations through the finite-product comparison.
- `pushforwardModuleFunctor` sends sheaves of `O`-modules to sheaves of modules over the direct-image ring (Stacks 03D1), using the same finite-product transport for the module structure and action. `pushforwardModulesAlong` follows it by restriction of scalars along a specified map `O' ⟶ f_*O`.
- For `O` on the target topos, `ringUnit` gives a morphism of sheaves of rings `O ⟶ f_*f⁻¹O`. On sections its underlying map is the unit of the adjunction on sheaves of sets. The lemmas `ringAddObj_comp`, `ringMulObj_comp`, `ringZeroObj_comp` and `ringOneObj_comp` compare transport in two steps with transport along the composite. These comparisons and naturality show that the unit respects the ring operations.

## Watch for

The direct-image and restriction constructions allow noncommutative rings and independent section universes; they assume that the forgetful functors from rings and from additive groups to sets send sheaves to sheaves (`HasSheafCompose`). `Stacks.forgetCommRingSheaf`, the functor from sheaves of commutative rings to sheaves of rings, takes the corresponding property of forgetting commutativity as a hypothesis. The ring unit is constructed directly from the set-sheaf adjunction, for use in Stacks 03D3. The module docstring also announces internal commutative-ring and module objects in sheaves of sets, an object-level direct image of a module with a package of its transported operations, the product comparison f_*(A × B) ≅ f_*A × f_*B, the identification of the direct-image ring's underlying sheaf of sets, and two-step transport of negation; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 3.1.2 | `preservesFiniteProductsPushforward` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 85 declarations of the source file 18 are kept. The 67 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 18 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.

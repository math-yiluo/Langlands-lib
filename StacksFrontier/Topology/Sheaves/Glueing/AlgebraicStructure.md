# Gluing sheaves of abelian groups

Module `StacksFrontier.Topology.Sheaves.Glueing.AlgebraicStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space and (U_i)_{i ∈ I} a family of opens. Sheaves of abelian groups F_i on the U_i glue along isomorphisms φ_ij on the overlaps into a presheaf of abelian groups on X, and the result is a sheaf (Tag 00AM, the abelian-group case). The construction reuses the gluing of sheaves of sets of Tag 00AL from `StacksFrontier.Topology.Sheaves.Glueing.Sheaf`.

## Definitions

`TopCat.Sheaf.AddLocalPresheaf X U` is a presheaf of abelian groups on an open U, given by groups F(V) in `AddCommGrpCat` for the opens V of X contained in U, with restriction maps satisfying `map_id` and `map_map`. `AddLocalPresheaf.toLocalPresheaf` is the underlying presheaf of sets, with the simp lemmas `toLocalPresheaf_obj` and `toLocalPresheaf_map`.

`TopCat.Sheaf.AddGlueData X U` consists of an `AddLocalPresheaf` F_i on each U_i whose underlying presheaf of sets is a sheaf, and of group isomorphisms φ_ij : F_i(V) ≅ F_j(V) for every open V ⊆ U_i ∩ U_j that commute with restriction (`trans_map`) and satisfy φ_jk ∘ φ_ij = φ_ik on V ⊆ U_i ∩ U_j ∩ U_k (`trans_trans`). `AddGlueData.toGlueData` forgets it to gluing data of sheaves of sets, and `toGlueData_sheaf` and `toGlueData_trans` describe its components.

For an open W, `sectionsAddSubgroup W` is the subgroup of ∏_i F_i(W ∩ U_i) of the families (s_i) with φ_ij(s_i|) = s_j| on W ∩ U_i ∩ U_j, that is the equalizer of two homomorphisms. `sectionsProdMap` is componentwise restriction on the product, `sectionsMapHom` the induced restriction of glued sections, and `gluedAddPresheaf` the resulting presheaf W ↦ `sectionsAddSubgroup W` of abelian groups on X.

## Main results

- `gluedAddPresheaf_forget`: composing `gluedAddPresheaf` with the forgetful functor gives exactly the glued presheaf of sets of the underlying gluing data. This is an equality of functors that holds by definition.
- `gluedAddPresheaf_isSheaf`: `gluedAddPresheaf` is a sheaf. The proof transfers the sheaf condition of the glued sheaf of sets through the forgetful functor of abelian groups, which preserves limits and reflects isomorphisms.

## Watch for

No hypothesis says that the U_i cover X; the glued presheaf is a sheaf for any family of opens. The space, the index set and the groups live in one universe. The module docstring also announces the same gluing for sheaves of R-modules, comparison homomorphisms with the F_i and the glued sheaf as a bundled object; these are not in the file.

The module docstring also cites Tag 007L.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `gluedAddPresheaf_forget` |  |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `gluedAddPresheaf_isSheaf` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.7 | `gluedAddPresheaf_isSheaf` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Glueing/AlgebraicStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 27 are kept. The 31 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.

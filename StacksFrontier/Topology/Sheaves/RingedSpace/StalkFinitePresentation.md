# Stalks of a finitely presented sheaf of modules

Module `StacksFrontier.Topology.Sheaves.RingedSpace.StalkFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Y be a ringed space in `RingedSpace.{u, u}` and F a sheaf of 𝒪_Y-modules (Mathlib's `SheafOfModules` over the structure sheaf). The file proves that if F is of finite presentation, every stalk F_x is a finitely presented 𝒪_{Y,x}-module.

## Main results

- `Module.finitePresentation_of_gens_rel`: over any ring A, a module M with finitely many generators g_k and finitely many relations r_l (each ∑_k r_{lk} g_k = 0) such that every relation among the g_k is an A-combination of the r_l is finitely presented. The kernel of A^Gen ⟶ M is the span of the r_l, which is finitely generated.
- `Stacks.SheafOfModules.finitePresentation_stalk`: for F with Mathlib's `[F.IsFinitePresentation]` and x ∈ Y, the stalk of the underlying abelian sheaf at x, with the module structure `stalkModule F x`, is a finitely presented 𝒪_{Y,x}-module.

The proof takes a local presentation of F near x (`LocalPresentation`, from `nonempty_localPresentation`) and applies the algebraic criterion to the germs of its generators and relations. The germs generate the stalk because every element is the germ of a section that is locally a combination of the generators. `exists_ringGerm_rel` shows that a relation among the germs, with coefficients germs of sections over a neighbourhood, comes from the given relations: the relation holds on a smaller neighbourhood, where the presentation expresses its coefficients through the relations.

`ringGerm` is the germ of a section of the structure sheaf in the `CommRingCat`-valued stalk, with the lemmas `ringGerm_resR`, `ringGerm_mul`, `ringGerm_sum` and `exists_ringGerm_eq`; `germ_commRingCat_smul` says that the germ of a • m is the germ of a acting on the germ of m, and `exists_germ_eq` that every element of F_x is the germ of a section.

The module docstring mentions an instance form of the main theorem, which is not in the file. It cites Tag 01BN.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.0.5 | `Module.finitePresentation_of_gens_rel` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/RingedSpace/StalkFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.instFinitePresentationStalk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

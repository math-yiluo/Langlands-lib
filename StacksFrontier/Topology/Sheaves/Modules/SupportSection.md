# Germs and the support of a sheaf of modules

Module `StacksFrontier.Topology.Sheaves.Modules.SupportSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space in `RingedSpace.{u, u}`, with carrier and structure sheaf in one universe, and F a sheaf of 𝒪_X-modules in the library's structure `ModuleSheaf X` (a presheaf of modules over the structure presheaf of rings whose underlying presheaf of abelian groups is a sheaf).

The file has three definitions in the namespace `AlgebraicGeometry.RingedSpace.ModuleSheaf`. `abPresheaf F` is the underlying `Ab`-valued presheaf of F, on which stalks and germs are taken. `sectionGerm F U x hx s` is the germ s_x ∈ F_x of a section s ∈ F(U) at a point x ∈ U. `supp F` is the support of F: the set of points x at which the stalk F_x has a nonzero element. The support of F is EGA 0 3.1.6.

The file proves nothing about these definitions. Its module docstring, which cites Tags 01AT and 01AU, also announces the support of a section of F or of 𝒪_X and results on closedness and on supports of sums, scalar multiples and images; the file holds none of them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.1.6 | `supp` | Supp(F) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/SupportSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.ModuleSheaf.isClosed_suppSection`, `AlgebraicGeometry.RingedSpace.ModuleSheaf.mem_supp_iff`, `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection`, `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection_add_subset`, `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection_map_subset`, `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection_smul_subset`, `AlgebraicGeometry.RingedSpace.ringSectionGerm`, `AlgebraicGeometry.RingedSpace.suppRingSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

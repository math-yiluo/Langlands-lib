# Perfect objects and perfect modules over a ring

Module `StacksFrontier.Homology.Perfect.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines perfect objects of the derived category of modules over an arbitrary ring and the corresponding notion for a single module.

- `StacksDraft.Perfect.IsPerfect` requires an isomorphism in the derived category to `DerivedCategory.Q.obj P` for a cochain complex `P` of finitely generated projective modules. The bounds `IsStrictlyGE a` and `IsStrictlyLE b` require the terms to vanish outside `[a, b]`.
- `StacksDraft.Perfect.IsPerfectModule` applies that predicate to the module placed in degree zero by `DerivedCategory.singleFunctor`.

These are the library's predicates. The isomorphism is recorded under `Nonempty`, and the ring, module carriers and derived morphisms can inhabit independent universes.

The definitions are Tag 0657 (1) and (2), with affine-case references to SGA 6 I 4.8 and SGA 6 II 2.2.1.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0657](https://stacks.math.columbia.edu/tag/0657) | `IsPerfect` | (1) |
| [0657](https://stacks.math.columbia.edu/tag/0657) | `IsPerfectModule` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 4.8 | `IsPerfect` | affine (ring) case |
| SGA | 6 II 2.2.1 | `IsPerfect` | affine case, perfect |
| SGA | 6 I 4.8 | `IsPerfectModule` | affine case, module |
| SGA | 6 II 2.2.1 | `IsPerfectModule` | affine, degree-0 module |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.

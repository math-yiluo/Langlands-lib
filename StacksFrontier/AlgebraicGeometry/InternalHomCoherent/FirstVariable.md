# Internal Hom takes colimits in the first variable to limits

Module `StacksFrontier.AlgebraicGeometry.InternalHomCoherent.FirstVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with all universes equal (`RingedSite.{u, u, u}`), and consider sheaves of modules over its sheaf of rings. `sheafInternalHom X F G` is the internal Hom of two sheaves of modules, the internal-Hom presheaf, which is a sheaf because G is. `internalHomMapLeft` is precomposition with a morphism F ⟶ F′ in the first variable, and `internalHomFirstFunctor X G` is F ↦ SheafHom(F, G) as a functor into the opposite category of sheaves of modules.

The instance `internalHomFirstFunctor_preservesColimitsOfSize` says that this functor preserves colimits of every size, that is, internal Hom against a fixed sheaf G takes colimits in the first variable to limits. The proof shows that the functor is left adjoint to its own opposite: a morphism A ⟶ SheafHom(B, G) amounts to a natural bilinear pairing of A and B into G, so transposition is an involution exchanging A and B, and it serves as unit and counit.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 12.2 | `internalHomFirstFunctor_preservesColimitsOfSize` | partial, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InternalHomCoherent/FirstVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.InternalHom.sheafInternalHom_eq_sheafHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

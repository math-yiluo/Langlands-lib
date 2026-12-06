# Sheaves of modules on a ringed space

Module `StacksFrontier.Topology.Sheaves.Basis.ModuleFMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds two definitions in `AlgebraicGeometry.RingedSpace`, for a ringed space X of Mathlib's `RingedSpace.{u, u}` (a sheafed space of commutative rings).

- `presheafRing X` is the structure sheaf 𝒪_X composed with the forgetful functor from commutative rings to rings, a presheaf of rings on X.
- `ModuleSheaf X` is a structure with two fields: `toPresheaf`, a `PresheafOfModules` over `presheafRing X` with sections in universe u, and `isSheaf`, the sheaf condition for its underlying presheaf of abelian groups.

The file proves nothing about them. Its module docstring announces f-maps between module sheaves along a morphism of ringed spaces, systems of such maps on a basis of the target, and the unique extension of a system on a basis to an f-map (Tag 009W); none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Basis/ModuleFMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 6 are kept. The 39 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

# The module-valued Čech complex of a sheaf of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, V an open of X and (U_i)_{i∈ι} a family of opens with V = ⋃ U_i (the hypothesis `hU`). The space, the rings, the modules and the index type live in separate universes; `UnivLE.{uI, uM}` makes the index type small enough for products in the module universe.

- `SectionRing R V` is the ring R(V), and `coverObject U hU i` is U_i as an object of the slice category `Over V`.
- `sectionsPresheafFunctor V` sends a sheaf of R-modules F to its restriction to the opens contained in V, regarded as a presheaf of R(V)-modules (each F(W) by restriction of scalars along R(V) → R(W)); `sectionsPresheaf V F` is its value at F.
- `cechComplexFunctorOfCover V U hU` composes this functor with Mathlib's `cechComplexFunctor` for the family `coverObject U hU`. It is the Čech complex Č^•((U_i), F) as an ℕ-indexed cochain complex of R(V)-modules, functorial in F. `cechComplex V U hU F` is its value, and the simp lemma `cechComplexFunctorOfCover_obj` identifies the two by `rfl`.

`underlying_isFlasque` proves that the sheaf of abelian groups underlying an injective sheaf of R-modules is flasque, since its restriction maps are surjective by `InjectiveRestriction.injective_restriction_surjective`. It is a special case of SGA 4 V 4.6.

The module docstring says that the Čech acyclicity of flasque abelian sheaves (Tag 09SZ) is not available; the library proves it as `Stacks.Cohomology.FlasqueCech.isZero_cechComplex_homology_of_isFlasque`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 4.6 | `underlying_isFlasque` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/ModuleValuedComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

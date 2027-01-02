# Density

Module `StacksFrontier.CategoryTheory.Sites.Density`.

## Selected declarations

- `CategoryTheory.Sheaf.sectionEquiv_sheafifiedYoneda_map` (theorem)
- `CategoryTheory.Sheaf.sectionEquiv_symm_comp` (theorem)
- `CategoryTheory.Sheaf.sheafifiedYoneda_map` (theorem)
- `CategoryTheory.Sheaf.sheafifiedYoneda_obj` (theorem)
- `CategoryTheory.Sheaf.tautologicalSection` (definition)
- `CategoryTheory.Sheaf.sectionEquiv` (definition)
- `CategoryTheory.Sheaf.coconeOfRepresentable` (definition)
- `CategoryTheory.Sheaf.sectionEquiv_map_comp` (theorem)
- `CategoryTheory.Sheaf.indexingDiagram` (definition)
- `CategoryTheory.Sheaf.mono_sheafifiedYoneda_map` (theorem)
- `CategoryTheory.Sheaf.map_op_tautologicalSection` (theorem)
- `CategoryTheory.Sheaf.sectionEquiv_id` (theorem)
- `CategoryTheory.Sheaf.sheafifiedYoneda` (definition)
- `CategoryTheory.Sheaf.sectionEquiv_comp` (theorem)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`
- `StacksFrontier.Compat435.DenseAtYoneda`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Density.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 62 · sga "4 V 2.4.1" — `theorem sheafifiedYoneda_obj (X : C) :`
- Line 79 · sga "4 IV 8.2" "partial" · sga "4 VIII 7.9.1" — `noncomputable def sectionEquiv {X : C} {F : Sheaf J (Type max u v)} :`
- Line 173 · sga "4 IV 6.3" "for each sheaf F" — `noncomputable def colimitOfRepresentable : IsColimit (coconeOfRepresentable J F) :=`

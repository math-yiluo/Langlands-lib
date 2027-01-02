# Injective Surjective

Module `StacksFrontier.CategoryTheory.Sites.Sheafification.InjectiveSurjective`.

## Selected declarations

- `isSurjective_iff_isLocallySurjective` (theorem)
- `IsInjective` (definition)
- `epi_iff_isSurjective` (theorem)
- `IsSurjectiveSheafType` (definition)
- `mono_iff_isInjective` (theorem)
- `isIso_iff_isInjective_and_isSurjective` (theorem)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Sheafification/InjectiveSurjective.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 62 · sga "3 I 1.2" "more general" — `theorem mono_iff_isInjective {F G : Sheaf J (Type max v u)} (φ : F ⟶ G) :`
- Line 70 · sga "3 I 1.2" "more general" · sga "3 IV 4.4.3" "special case" · sga "3 IV 4.4.8" "special case" · sga "3 VIB 10.15" "more general" · sga "3 VIIA 8.1.4" "partial" · sga "4 II 5.1" "special case" — `theorem epi_iff_isSurjective {F G : Sheaf J (Type max v u)} (φ : F ⟶ G) :`
- Line 83 · sga "3 IV 4.4.4" "iso ⇔ inj + surj" · sga "3 IV 4.3.2.1" "more general" · sga "4 II 4.2" "special case" — `theorem isIso_iff_isInjective_and_isSurjective {F G : Sheaf J (Type max v u)}`

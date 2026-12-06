# Transporting a ring structure along a finite-product-preserving functor

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a sheaf of rings `R` on a site `(C, J)` and a functor `P` from sheaves of types to types that preserves finite products, the file makes `P` applied to the underlying sheaf of sets of `R` into a ring, functorially in `P`. Along the way it builds an element calculus for finite-product-preserving functors to types and proves a sheaf condition for presheaves of rings without any universe restriction.

## Main definitions and results

- `CategoryTheory.Functor.prodObjEquiv P A B`: for `P : D ⥤ Type t` preserving finite products, a bijection `P(A ⨯ B) ≃ P A × P B`, with inverse `prodObjMk`. Simp lemmas compute `P.map` on `prod.lift`, `prod.map`, product comparison maps and maps to the terminal object, whose image is a singleton.
- `CategoryTheory.Sheaf.sectionsFunctor J X`: sections over `X` of a sheaf of types, a functor preserving finite products; `hom_ext_sections` (morphisms agreeing on all sections are equal) and `sectionsRestrict` (restriction as a natural transformation).
- `CategoryTheory.Presheaf.isSheaf_ringCat_of_isSheaf_forget`: a presheaf of rings `Cᵒᵖ ⥤ RingCat.{w}` whose underlying presheaf of types is a sheaf is a sheaf. The helper `eq_of_isSheaf` says two sections of a sheaf of types that agree on a cover are equal.
- `binaryOpHom`, `unaryOpHom`, `constHom`: morphisms of sheaves of types `A ⨯ B ⟶ E`, `A ⟶ E`, `⊤ ⟶ E` built from natural pointwise operations on sections.
- `ringSheaf R`: the underlying sheaf of sets of `R : Sheaf J RingCat.{w}`, with its operations `ringAddHom`, `ringMulHom`, `ringNegHom`, `ringZeroHom`, `ringOneHom` as morphisms of sheaves of types; lemmas such as `ringAddHom_assoc` and `ringHom_left_distrib` state the ring axioms as identities of morphisms out of any sheaf of types `Z`.
- `CategoryTheory.Sheaf.ringObjRing R P`: the ring structure on `P.obj (ringSheaf R)`, whose operations (`ringAddObj`, `ringMulObj`, ...) are the images of these morphisms under `P`.
- `ringObjHom R θ`: a natural transformation `θ : P ⟶ Q` gives a ring homomorphism between the transported rings.

## Proofs

The sheaf condition amalgamates the underlying functions of a compatible family of ring homomorphisms and checks the homomorphism equations after restriction to the cover, by separatedness. The axioms of `ringObjRing` are the morphism-level axioms, checked on sections, pushed through `P` and evaluated at `prodObjMk` triples or single elements; the ring is assembled with `Ring.ofMinimalAxioms`.

## Watch for

- `isSheaf_ringCat_of_isSheaf_forget` is one direction only, but unlike Mathlib's `Presheaf.isSheaf_iff_isSheaf_forget` it needs no size condition between the universe of the rings and that of the site.
- `ringObjRing` is a `def`, not an instance; it has to be installed with `letI`.
- The ring-operation part assumes `J.HasSheafCompose (forget RingCat.{w})`.
- `sectionsFunctor` is deliberately a `def` and not an `abbrev`, so that its simp lemmas match syntactically.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullback/RingTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 70 declarations of the source file 69 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Sheaf.sectionsFunctor_map_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

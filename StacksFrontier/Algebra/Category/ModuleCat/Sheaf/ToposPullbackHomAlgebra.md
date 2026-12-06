# Algebra of generalized elements and inverse image

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackHomAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` and a sheaf of `R`-modules `M`, generalized elements of shape `Z` are maps from the sheaf of sets `Z` to the underlying sheaves of sets of `R` and `M`. The instances `homRing`, `homAddCommGroup` and `homModule` give these maps their algebraic structures by applying ring and module transport to the represented functor `Hom(Z, −)`. The underlying ring and additive-group forgetful functors are assumed to preserve sheaves where these structures are used.

## Main definitions and results

- For a finite-product-preserving functor to types, `Functor.piObjEquiv` identifies the elements of the image of a finite indexed product with the family of elements of the images. `Functor.piObjMk` constructs an element with given components.
- Evaluating a generalized element via a finite-product-preserving functor at a fixed element of the image of `Z` respects addition, multiplication, zeros, scalar action and finite sums. The results include `map_hom_smul`, `map_hom_sum` and their versions for evaluation on sections; `evalAddHom` and `evalRingAddHom` bundle evaluation as additive maps. Precomposition with a fixed map is compatible with multiplication, zeros, scalar action and finite sums, including `comp_hom_smul`.
- For a finite-product-preserving functor Φ between categories of sheaves of sets and a map c to Φ(Z), `inverseImageRingElt` and `inverseImageModuleElt` apply Φ to a generalized element and then precompose with c. They preserve addition and zero; ring multiplication and the module scalar action have separate compatibility lemmas. `inverseImageRingAddHom` and `inverseImageAddHom` give additive maps, yielding the two finite-sum transport formulas.
- With sectionwise commutativity as a hypothesis, `hom_mul_comm` and `pullback_sections_mul_comm` give commutativity for generalized elements and for sections of the transported ring.

The proofs identify the algebraic operations with composites through binary products or the terminal object, use their preservation by the functors, and obtain finite-sum formulas from the additive maps. The module docstring calls evaluation and inverse image ring homomorphisms and lists lemmas on the unit, the precomposition statements for addition and module addition, and the two general shapes behind the inverse-image statements (through a product lift and through a map to the terminal object); none of these is in the file, whose bundled maps are only additive.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackHomAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 82 declarations of the source file 61 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 16 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# Bilinear maps of presheaves of modules and local bijections

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Algebras`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a presheaf of rings on a site `(C,J)`. A `Stacks.BilinearMap M N P` is a family of biadditive maps on sections of presheaves of `R`-modules, linear in each variable for the ring of sections and compatible with restriction. The operations `flip`, `compLeft` and `compRight` exchange the variables and precompose in the corresponding variable.

For a morphism `α : M ⟶ M'`, `Stacks.BilinearMap.Factors α β` means that `β` has the same value on two first arguments with the same image under `α`. If `P` is separated, local injectivity of `α` implies this condition (`factors_of_isLocallyInjective`), and local surjectivity of `α` makes precomposition injective (`compLeft_injective`). If `P` is a sheaf, local surjectivity and the factor condition suffice for `extendOfFactors`, a bilinear extension to `M' × N`. In particular, for a locally bijective `α` the extension `Stacks.BilinearMap.extend` exists, and `compLeftEquiv` makes precomposition along `α` a bijection with inverse `extend`; `compRightEquiv` gives the corresponding statement in the second variable by exchanging factors.

For sections `a` of `M'` and `b` of `N` over an object, the arrows along which `a` lifts to `M` form a covering sieve. The values of `β` on a lift of `a` and the restriction of `b` agree on overlaps by the factor condition, so they glue uniquely (`existsUnique_extendOfFactors`). Separatedness checks linearity and naturality locally (`Stacks.eq_of_forall_lift`, `Stacks.eq_of_forall_lift₂`), using intersections of lifting sieves when comparing two sections.

The ring need not be commutative, the module universes may differ, and there is no algebra or tensor-product construction in this file. The module docstring names `Stacks.BilinearMap.existsUnique_extend` as the main result; it is not in this file, whose counterpart is `existsUnique_extendOfFactors`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Algebras.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 46 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.BilinearMap.compRightEquiv_apply`, `Stacks.BilinearMap.eq_extendVal`, `Stacks.BilinearMap.existsUnique_extend`, `Stacks.BilinearMap.extendVal_add_left`, `Stacks.BilinearMap.extendVal_add_right`, `Stacks.BilinearMap.extendVal_app`, `Stacks.BilinearMap.extendVal_naturality`, `Stacks.BilinearMap.extendVal_smul_left`, `Stacks.BilinearMap.extendVal_smul_right`, `Stacks.BilinearMap.map_extendVal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

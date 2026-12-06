# Essential monomorphisms

Module `StacksFrontier.Algebra.Module.Essential`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a category with a zero object and pullbacks, for a monomorphism `i : A ⟶ B`, `Module.IsEssentialMono i` says that every subobject `B' ≠ ⊥` of `B` has `B' ⊓ Subobject.mk i ≠ ⊥`; despite the namespace, the definition is categorical. `Module.isEssentialMono_comp` gives closure under composition: a nonzero subobject of the target of `j` meets the image of `j`, so its pullback along `j` is nonzero and meets the image of `i`, and mapping back along `j` gives a nonzero intersection with the image of `i ≫ j`.

For a ring `R`, not necessarily commutative, and a submodule `M` of `N : ModuleCat R`, `Module.isEssentialMono_subtype_iff` says that the inclusion is essential if and only if every nonzero `x : N` has a scalar multiple `r • x` that is nonzero and lies in `M`. It specializes a private criterion for any monomorphism of modules, with `LinearMap.range` in place of `M`. One implication takes the submodule spanned by `x`; the other picks a nonzero element of an arbitrary nonzero submodule.

The module docstring also announces essential epimorphisms, their closure under composition and descent to a quotient, the stability of essential subobjects under intersection, and the case of filtered colimits; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08XJ](https://stacks.math.columbia.edu/tag/08XJ) | `IsEssentialMono` | essential_injection |
| [08XK](https://stacks.math.columbia.edu/tag/08XK) | `isEssentialMono_comp` | essential_extension_trans |
| [08XM](https://stacks.math.columbia.edu/tag/08XM) | `isEssentialMono_subtype_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Essential.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 5 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

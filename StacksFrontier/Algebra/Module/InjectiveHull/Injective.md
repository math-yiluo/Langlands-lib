# Essential subobjects, direct sums, and polynomial extension

Module `StacksFrontier.Algebra.Module.InjectiveHull.Injective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, a morphism is monic if its restriction to an essential subobject is monic (`Module.mono_of_isEssentialMono_of_comp_mono`). The kernel meets that subobject trivially; essentiality then forces the kernel itself to vanish.

Over a commutative Noetherian ring, an arbitrary direct sum of injective modules is injective (`Module.directSum_injective`, [Stacks Project, Tag 08XV](https://stacks.math.columbia.edu/tag/08XV)); the summands live in a universe at least as large as that of the index type. In the maximal-extension proof, consider adjoining one element to the domain of a partial extension. The ideal of scalars sending it into the old domain is finitely generated, so the images of those multiples are all supported on a single finite set of summands. Injectivity in those summands gives the value at the new element that makes the extension well-defined.

If `E` is injective over a commutative Noetherian ring `A`, then `A[X] ⊗_A E` has injective dimension at most one over `A[X]` (`tensorProduct_polynomial_hasInjectiveDimensionLE`, [Stacks Project, Tag 0A6J](https://stacks.math.columbia.edu/tag/0A6J)). The scalar extension is injective as an `A`-module by the direct-sum result. Writing it as `P`, the proof embeds it in the coinduced module `C = Hom_A(A[X], P)` by `p ↦ (q ↦ q • p)`. The cokernel is another copy of `C`: the second map sends `f` to `q ↦ f(X q) - X • f(q)`, is surjective by recursion on the monomial basis, and has kernel given by the embedding. Coinduction gives injectivity of both copies of `C`. The proof handles the module universes using a lift and an Artin–Rees argument; along the way `small_quotient_annihilator` shows that `A ⧸ Ann(E)` is small in the universe of `E`.

The module docstring also lists the splitting of injective submodules, maps into a localization at a prime and the injectivity of the localization of a reduced ring at a minimal prime; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08XV](https://stacks.math.columbia.edu/tag/08XV) | `directSum_injective` |  |
| [0A6J](https://stacks.math.columbia.edu/tag/0A6J) | `tensorProduct_polynomial_hasInjectiveDimensionLE` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/InjectiveHull/Injective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 32 are kept. The 3 left out are not needed by the results for which the extract is made: `Module.bijective_hom_localizationAtPrime`, `Module.exists_linearEquiv_prod_of_injective`, `Module.injective_localizationAtPrime_of_minimal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# The canonical map to the associated graded module

Module `StacksFrontier.RingTheory.Sequence.QuasiRegular.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite family f in a commutative ring R, write J for its generated ideal and let M be an R-module. This file constructs the polynomial comparison map that expresses quasi-regularity of f on M and gives an equivalent test in terms of homogeneous relations.

- `Jid` and `JpowM` give J and the filtration submodules JⁿM. `Source` is the polynomial ring over R/J on the family variables tensored with M/JM over R/J. `Target` is the direct sum of the pieces `Tcomp`, namely JⁿM/Jⁿ⁺¹M.
- `Target_MvPoly_Module` makes the target a polynomial module, with Xᵢ acting in each degree by multiplication by fᵢ and raising the degree by one.
- `quasiRegularCanonicalMap` sends Xᵉ ⊗ m̄ to the class of the evaluated monomial times m in the piece of total degree |e|. `canonicalMap_srcMono` gives this formula, and `canonicalMap_MvPolynomial_linear` gives compatibility with polynomial scalars. `quasiRegularCanonicalMap_surjective` holds for every family.
- `mem_of_sum_fpow_smul_mem` deduces from injectivity that, for a finite set of multi-indices e of degree n, a relation ∑ fᵉ • mₑ in Jⁿ⁺¹M puts every coefficient mₑ in JM, even when distinct multi-indices give equal values fᵉ. `injective_of_mem_of_sum_fpow_smul_mem` proves the converse when this holds in every degree. For repeated multi-indices, `sum_filter_mem_of_injective` controls the sum of their coefficients.
- `quasiRegularCanonicalMap_srcMap` gives the commuting comparison square for an R-algebra S and an R-linear map from M to a compatible S-module. The comparison maps apply that map to coefficients and to classes in the filtration.

The monomial basis defines the comparison by bilinear extension, and the elements fᵉ • m with |e| = n and m in M span JⁿM, giving surjectivity. The coefficient test uses `srcFinsuppEquiv` to read the source as finitely supported coefficient families and projects the image onto each graded summand.

The canonical map is packaged as a linear map over R/J, with polynomial linearity supplied by a separate theorem. The comparison square needs neither flatness nor a tensor-product identification of the target module. The module docstring also lists a theorem that the canonical map is graded; that theorem is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [061N](https://stacks.math.columbia.edu/tag/061N) | `quasiRegularCanonicalMap` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.3 | `Jid` |  |
| EGA | 0 19.5.6.2 | `Tcomp` | gr_J^n(B) = J^n/J^(n+1) |
| EGA | 0 19.5.6.2 | `qrRbar` | E_0 = C = B/J |
| EGA | III 1.1.4 | `qrMbar` |  |
| EGA | IV 16.11.1 | `fpow` | 16.11.1.4, special case |
| EGA | IV 16.11.1 | `qrMdeg` | 16.11.1.2, special case |
| EGA | 0 15.1.5 | `phiMono` | partial |
| EGA | 0 15.1.5 | `canonicalBilin` | partial |
| EGA | 0 15.1.1 | `quasiRegularCanonicalMap` |  |
| EGA | 0 15.1.4 | `quasiRegularCanonicalMap` |  |
| EGA | 0 15.1.5 | `quasiRegularCanonicalMap` | special case |
| EGA | 0 15.2.1 | `quasiRegularCanonicalMap` | special case |
| EGA | 0 17.1.1 | `quasiRegularCanonicalMap` | more general |
| EGA | IV 19.5.1 | `quasiRegularCanonicalMap` |  |
| EGA | IV 19.5.4 | `quasiRegularCanonicalMap` | more general |
| EGA | IV 19.6.2 | `quasiRegularCanonicalMap` | special case |
| EGA | IV 19.7.1 | `quasiRegularCanonicalMap` | special case |
| SGA | 7 X 2.14 | `tgtDeg` | special case |
| EGA | 0 15.1.1 | `canonicalMap_srcMono` | partial |
| EGA | 0 15.1.5 | `canonicalMap_srcMono` | partial |
| EGA | 0 15.1.1 | `quasiRegularCanonicalMap_surjective` |  |
| EGA | 0 17.1.1 | `quasiRegularCanonicalMap_surjective` | more general |
| EGA | IV 19.6.2 | `quasiRegularCanonicalMap_surjective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Sequence/QuasiRegular/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 89 declarations of the source file 87 are kept. The 2 left out are not needed by the results for which the extract is made: `canonicalMap_graded`, `srcDeg`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 23 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.

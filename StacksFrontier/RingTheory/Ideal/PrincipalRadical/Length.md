# Bounding minimal primes by the length of a parameter quotient

Module `StacksFrontier.RingTheory.Ideal.PrincipalRadical.Length`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`natCard_minimalPrimes_le_length_quotient_span_singleton`: let R be a Noetherian local ring with `ringKrullDim R = 1` and x an element of the maximal ideal lying in no minimal prime. Then `R ⧸ (x)` has finite length, and that length is at least the number of minimal primes of R.

The proof maps R diagonally into the product `∏ R ⧸ 𝔭` over the minimal primes 𝔭. Each factor contributes at least one to the length of the product modulo x, multiplication by x is injective on the product, and the cokernel of the diagonal map has finite length because R has dimension one. So the length of the product modulo x equals that of the image of R modulo x, which is a quotient of `R ⧸ (x)`.

The module docstring also announces estimates for powers of x and for systems of parameters through the Hilbert–Samuel polynomial; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BWT](https://stacks.math.columbia.edu/tag/0BWT) | `natCard_minimalPrimes_le_length_quotient_span_singleton` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/PrincipalRadical/Length.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 11 are kept. The 45 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

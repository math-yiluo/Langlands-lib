# The dimension inequality using minimal primes

Module `StacksFrontier.RingTheory.DimensionFormulaMinimalPrimes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be of finite type with `R` Noetherian, q a prime of `S` lying over p. `Ideal.underResidueTrdeg R r` is the transcendence degree of κ(r) over κ(r ∩ R) for a prime r of `S`, as a natural number (via `Cardinal.toNat`).

- `height_add_trdeg_residue_le_of_forall_minimalPrimes`: if E ∈ ℕ∞ bounds `Ideal.underResidueTrdeg R r` for every minimal prime r of `S` contained in q, then height(q) + trdeg_κ(p) κ(q) ≤ height(p) + E. Neither ring need be a domain and `R → S` need not be injective.
- `Ideal.exists_mem_minimalPrimes_le_height_map`: every natural number n ≤ height(q) satisfies n ≤ height(q/r) in `S ⧸ r` for some minimal prime r ⊆ q, because a chain of primes ending at q starts above a minimal prime.
- `Ideal.underResidueTrdeg_eq_toNat_trdeg_quotient` identifies `Ideal.underResidueTrdeg R r` with the transcendence degree of `S ⧸ r` over `R ⧸ (r ∩ R)`.

The main theorem is proved one natural number below height(q) at a time (`ENat.add_le_of_forall_natCast_le`): for the minimal prime r so obtained, the dimension inequality `height_add_trdeg_residue_le` of `StacksFrontier.RingTheory.DimensionFormula.GeneratorInduction` is applied to the injective finite-type extension of domains `R ⧸ (r ∩ R) → S ⧸ r`; the residue-field transcendence degree at the images of p and q equals that of κ(q) over κ(p) (`toNat_trdeg_residue_map_quotientMk_eq`), and the height of the image of p is at most height(p).

Stacks Project, Tags 02IJ and 00P0.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DimensionFormulaMinimalPrimes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Ideal.algebraMap_quotient_under_comp_mk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

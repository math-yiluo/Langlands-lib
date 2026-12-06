# Contracting an extended prime under a flat map

Module `StacksFrontier.RingTheory.Ideal.SymbolicPower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`comap_map_eq_of_flat_isPrime`: for a flat ring map `φ : R → S` of commutative rings and a prime p of R whose extension `pS` is prime, the contraction of `pS` is p. The quotient `S ⧸ pS` is the base change of S to `R ⧸ p`, hence a flat module over the domain `R ⧸ p`, and it is nonzero because `pS` is a proper ideal; so it is torsion-free and faithful, and the map `R ⧸ p → S ⧸ pS` is injective, which is the claim.

The module docstring announces symbolic powers, their basic properties and their behaviour under flat base change; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/SymbolicPower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 1 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 8 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 6 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.

# Global sections under affine pushforward and transport of quasi-coherence

Module `StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of commutative rings `R → S`, `pushforwardSpecΓIso` identifies global sections of a module sheaf pushed forward along `Spec S → Spec R` with its global sections viewed by restriction of scalars. It is a natural isomorphism, obtained by evaluating Mathlib's `pushforwardCompModulesSpecToSheafIso` on the whole space. The lemma `isQuasicoherent_of_iso` transports quasi-coherence through an isomorphism of module sheaves. These are inputs to affine descent; the comparison with extension of scalars, comonadicity and the descent equivalence announced by the module docstring are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/FpqcQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 2 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

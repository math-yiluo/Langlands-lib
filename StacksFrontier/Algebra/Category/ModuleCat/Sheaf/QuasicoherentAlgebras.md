# Zeroth symmetric power of a module presheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasicoherentAlgebras`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf O of commutative rings and an O-module presheaf F with sections in the same universe, `PresheafOfModules.symPowZeroApp` identifies O(U) with Sym⁰ₒ₍ᵤ₎(F(U)) as an O(U)-module. The identification is the scalar inclusion viewed in the degree-zero submodule of the symmetric algebra.

Restriction from U to V acts on the symmetric algebra by the semilinear map induced by F(U) ⟶ F(V). This map carries a scalar to its restriction because it preserves the algebra maps. The sectionwise equivalences therefore assemble to `symPowZeroIso`, an isomorphism from the unit module presheaf to the zeroth symmetric power. No sheaf or quasi-coherence assumption is needed.

The module docstring describes the quasi-coherence of the exterior and symmetric algebras of a quasi-coherent module sheaf (Stacks Tag 01CL), together with the comparisons with pushforward and the presentations used to prove it. None of that is in the file, which keeps only the degree-zero identification above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 2 are kept. The 47 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

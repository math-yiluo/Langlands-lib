# Pages of the first spectral sequence of a double complex

Module `StacksFrontier.Algebra.Homology.SpectralSequence.DoubleComplex.Pages`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K` be a `ℤ × ℤ`-indexed double cochain complex in an abelian category `C`, with total complex `Tot(K)`; write `d₁` for the differential in the first index and `d₂` for that in the second. The spectral sequence is supplied, not constructed: `E : CohomologicalSpectralSequence C 0`, with isomorphisms `e` of its pages with `Z_r/(D_r ⊓ Z_r)` for the filtration of `Tot(K)` by a weight `w` monotone in both indices, and a hypothesis `hδ` that its differentials are induced by the total differential.

For a general weight, `exists_iso_onePage` and its choice `isoOnePage` say: if the line `q ↦ E₀(p, q)` is identified with a cochain complex `L`, differentials agreeing up to a unit `s` (`unitIso s X` is multiplication by `s`), and cycles of `L` are given lifts to `Z₁` and `Z₀`, then `E₁(p, q) ≅ L.homology q`, sending the class of a lift to the class of the cycle. `isoTwoPage` likewise gives `E₂(p, q) ≅ M.homology p` when the line `p ↦ E₁(p, q)` is identified with a complex `M`, through the page-turning isomorphism of `E`. `lineScIso` compares the short complexes of such lines.

For the filtration by the first coordinate, with the subobjects `F`, `Z`, `D` as arguments pinned to their formulas, `exists_iso_pages_totalFiltration₁` gives isomorphisms `E₀(p, q) ≅ (K.X p).X q` carrying the page-zero differential to `(-1)ᵖ d₂`, isomorphisms `E₁(p, q) ≅ (K.X p).homology q` carrying the next differential to the map induced by `d₁`, and some isomorphism of `E₂(p, q)` with the degree-`p` homology of the complex `p ↦ (K.X p).homology q`, with no compatibility stated. The page-zero isomorphism is the projection onto the single summand of first coordinate `p`; on page one, cycles of the column `K.X p` lift to `Z₁` and `Z₀`, and the total differential on such a lift gives the induced map. `row p` is the row of `K` with differential `d₁`.

The module docstring also announces the page identifications as definitions with their canonical maps, for both filtrations, and the theorems stating them; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Pages.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 22 are kept. The 41 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 15 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

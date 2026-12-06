# Bounded-above and unbounded derived extension of scalars

Module `StacksFrontier.Homology.Tor.DerivedExtensionScalars`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism f from a commutative ring R to a commutative ring A, the file constructs the left derived functor of A ⊗[R] − on bounded-above and on unbounded derived categories of modules. Both rings can have independent universes, with one module universe at least as large as both; derived category models are instance arguments.

In `CochainComplex.DerivedExtensionScalars`, `extensionOfScalarsComplex` extends scalars degreewise on ℤ-indexed cochain complexes and then localizes; it commutes with shifts (`extensionOfScalarsComplex_commShift`). `derivedExtensionScalars` (Tag 064H) is a functor D⁻(R) → D⁻(A): with `DerivedCategory.minusToPlusOp` and `DerivedCategory.plusOpToMinus`, the duality between `(D⁻ 𝒜)ᵒᵖ` and `D⁺(𝒜ᵒᵖ)`, it transports the bounded-below right derived functor of the opposite of extension of scalars, where projectives become injectives. It needs derived category instances for the opposite module categories as well.

The structure `TotalDerivedExtensionScalars f` packages a functor D(R) → D(A) that is additive, commutes with shifts and is triangulated, with a shift-compatible comparison to `extensionOfScalarsComplexGeneral f` exhibiting it as the total left derived functor of degreewise extension, preservation of each upper cutoff `IsLE n`, and invertibility of the comparison on bounded-above complexes of projectives and on K-flat complexes. `totalDerivedExtensionScalars_exists` proves that such a structure exists, `totalDerivedExtensionScalars` chooses one, and `derivedExtensionScalarsGeneral` is the same for rings in independent universes.

The existence proof uses K-flat resolutions as a left derivability structure on the homotopy category; exactness comes from closure of K-flat complexes under cones, commutation with shifts from the right-derived case read in opposite categories, and the upper cutoffs from the computation on bounded-above complexes of projectives, which are K-flat.

No result of the file compares `derivedExtensionScalars` with the unbounded functor or proves exactness or bounds for it, although the module docstring announces these.

Tag 06Y5 is cited for the total functor. The comments refer to Tag 064F and Tag 0650 for projective computation, Tag 06Y6 for exactness and shifts, and the dual of Tag 05TC for the upper cutoffs. The table of references below records special cases of SGA 4½ Rapport 4.1 and SGA 5 X 3.4 for the bounded-above construction and total existence, respectively.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064H](https://stacks.math.columbia.edu/tag/064H) | `derivedExtensionScalars` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Rapport 4.1 | `derivedExtensionScalars` | special case |
| SGA | 5 X 3.4 | `totalDerivedExtensionScalars_exists` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 44 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.

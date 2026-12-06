# Cohomology vanishing from a finite open cover

Module `StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.CoverInduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `G` be an abelian sheaf on a topological space with sheafification and `HasExt` for abelian sheaves, `U i` a family of opens and `J` a finite index set. Suppose `τ` is a function on finite index sets such that `Sheaf.H' G p (s.inf U)` vanishes for `p ≥ τ s` and every nonempty `s`. If `d ≥ |s| + τ s - 1` for every nonempty `s ⊆ J`, then `isZero_sheafCohomology_finsetSup` gives vanishing of `Sheaf.H' G p (J.sup U)` for all `p ≥ d`.

The proof is an induction on `J` with the Mayer–Vietoris step `isZero_sheafCohomology_sup`. After adjoining `U a`, the intersection of `U a` with the old union is the union of the `U i ⊓ U a`; its bounds use `τ (insert a s)` and allow degree `p - 1`. `finsetInf_inf` supplies the identity `s.inf (fun i ↦ f i ⊓ a) = s.inf f ⊓ a` for nonempty `s`. The empty union has zero cohomology in every degree, and the case of a single open uses the given bound directly.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/UniformVanishing/CoverInduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# Comparing affine fibre loci with scheme fibres

Module `StacksFrontier.RingTheory.GeometricallyIntegral.FibreLocusSchemeBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A → C` be a ring map (all rings in one universe), `p` a prime of `A`, `κ(p)` its residue field and `p.Fiber C = κ(p) ⊗[A] C`.

- `AlgebraicGeometry.geometricallyIrreducible_fiberToSpecResidueField_iff` and `AlgebraicGeometry.geometricallyIntegral_fiberToSpecResidueField_iff`: the scheme-theoretic fibre `fiberToSpecResidueField p` of `Spec C ⟶ Spec A` is geometrically irreducible (resp. geometrically integral) over `Spec κ(p)` if and only if the algebra `p.Fiber C` is geometrically irreducible (resp. geometrically integral) over `κ(p)`. Both follow by transporting a morphism property stable under base change along the isomorphism of arrows `Spec.fiberToSpecResidueFieldIso`.
- `Algebra.mem_geometricallyIrreducibleFibreLocus_iff_fiberToSpecResidueField`: `p` lies in `Algebra.geometricallyIrreducibleFibreLocus A C` if and only if that scheme-theoretic fibre is geometrically irreducible; it combines the first result with `Algebra.mem_geometricallyIrreducibleFibreLocus_iff`.

The module docstring also announces results on geometric reducedness, the reduced and integral loci, the open-set comparisons over a domain and the hypersurface examples; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/FibreLocusSchemeBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 4 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

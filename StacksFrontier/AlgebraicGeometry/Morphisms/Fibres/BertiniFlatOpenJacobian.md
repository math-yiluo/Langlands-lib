# Bertini smoothness from a Jacobian criterion on the divisor

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFlatOpenJacobian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `k` be algebraically closed, `X` smooth and quasi-compact over `k`, and suppose the immersion hypothesis `IsImmersive b' hb'` at a generating basis `b'`. Then `exists_nonempty_opens_subset_smoothLocus_of_jacobianAtDivisor_pointwise_of_basis` gives a nonempty open `U` of the parameter space whose preimage under the universal family `q` lies in the smooth locus of `q`, assuming `JacobianAtDivisor b` for every matrix size and a basis `b` that need not be `b'`. `JacobianAtDivisor b` asks: for every open `W` over which `q⁻¹(W) → 𝔸^r_k` is flat, every closed point `x` of `X`, every matrix `M` whose map has the kernel of the evaluation at `x` read in `b`, and every closed point `w` of `q⁻¹(W)` over `x` at which some form of `M` does not vanish, the divisor of the residue coordinates of `q(w)` is smooth over `κ(q(w))` at each of its points mapping to `w`.

The proof restricts to a nonempty open `W` over which the family is flat. At a closed point `x` of local dimension `n`, `exists_evalMatrix_of_basis` gives a surjective matrix with `n + 1` columns; the criterion places the non-smooth points over `x` in its common zero set `evalSubspaceOver`, so `topologicalKrullDim_fiber_nonSmoothToXOver_le_of_evalSubspace` bounds the fibre of the non-smooth locus by `dim V − (n + 1)`. As `n + 1 ≤ dim V`, adding `n` gives `dim V − 1`, the bound that `exists_nonempty_opens_subset_smoothLocus_of_closedPoints_over` needs. `smooth_specializedDivisor_forGeneral_of_jacobianAtDivisor_pointwise_of_basis` then gives smooth divisors for general vectors. The Jacobian condition is an input, not proved here. The module docstring lists further variants (the `_of_jacobian_flat`, `_of_basis` and plain `_pointwise` forms) that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFlatOpenJacobian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 8 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

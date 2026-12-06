# Symmetric powers and homogeneous polynomials in a basis

Module `StacksFrontier.LinearAlgebra.SymmetricPower.FreePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring R with a basis indexed by I, the symmetric-algebra isomorphism to `R[X_i : i ∈ I]` carries the degree-one image of M onto the span of the variables (`SymPow.map_range_ι`). Taking submodule powers gives equality of the image of the n-th symmetric power with the degree-n homogeneous submodule (`map_symmetricPower`), yielding `symmetricPowerEquivHomogeneousSubmodule`.

`gradedMvPolynomialHom` and `gradedMvPolynomialInv` package the underlying isomorphism in the two directions as graded ring maps, inverse by their elementwise formulas. `basisSymmetricPower` transports the monomial basis in degree n, indexed by finitely supported exponents of total degree n, back to the symmetric power. The basis index need not be finite. The module docstring announces freeness and finiteness of symmetric powers and free presentations of the symmetric and exterior powers of a freely presented module; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/LinearAlgebra/SymmetricPower/FreePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 10 are kept. The 6 left out are not needed by the results for which the extract is made: `SymPow.finite_symmetricPower`, `SymPow.free_symmetricPower`, `SymPow.symmetricPower_finiteFreePresentation`, `SymPow.symmetricPower_freePresentation`, `exteriorPower_finiteFreePresentation`, `exteriorPower_freePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.

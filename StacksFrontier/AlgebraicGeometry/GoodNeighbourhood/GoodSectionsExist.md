# Bertini construction of good sections through a closed point

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GoodSectionsExist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an algebraically closed field k, `AlgebraicGeometry.GoodNeighbourhood.existsGoodSections` gives an invertible sheaf L and sections `v₁,…,v_{d-1},w₀` in `GoodSections` for any normal integral H-projective k-scheme X, open `W ⊆ X` smooth of relative dimension `d ≥ 1`, and closed point `x ∈ W`. The curve `C=V(v₁,…,v_{d-1})` contains x, and the extra section is nonzero at x and cuts C in a nonempty smooth zero-dimensional subscheme inside W. The partial intersections and their intersections with the reduced boundary are smooth in the dimensions specified by `GoodSections` along C and `C ∖ W`, respectively.

For the induction, `CutInvariant` controls the dimensions of points on the intersections of the first j zero schemes with a bad locus B and a boundary Y. Their point dimensions are at most `d-2-j` and `d-1-j`, respectively. Each of the previous cuts also has the smoothness property `CutGood` on the preceding intersection and its boundary. `cutInvariant_zero` is the two starting dimension bounds. For proper X over algebraically closed k, `exists_cutInvariant_succ` and `exists_cutInvariant` use the system of sections of a power of an invertible sheaf vanishing on a closed subscheme supported at a single closed point. The system must generate off that support and give immersions off it, the ambient system must have a generating basis giving an immersion, and the space of sections on the closed subscheme must have dimension at most one. Both B and Y avoid that point; the iteration theorem also assumes the starting dimension bounds.

In the existence proof, Y is the reduced complement of W and B the union of the loci where X is not smooth of relative dimension d and where Y is not smooth of relative dimension d − 1; a sufficiently positive power of an ample line bundle supplies the linear systems. Bertini choices preserving the invariant and avoiding generic points reduce the dimensions until C misses B and meets the boundary transversely. A last general section avoids the boundary intersection, and ampleness forces it to meet C.

Reference: SGA 4, Exposé XI, Proposition 3.3 (the Bertini step).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/GoodSectionsExist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

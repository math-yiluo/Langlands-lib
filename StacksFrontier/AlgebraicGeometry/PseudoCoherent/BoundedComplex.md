# Pseudo-coherence for bounded complexes with pseudo-coherent terms

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cochain complex bounded above by b, `exists_distTriang_single_stupidTruncLE` splits off the term at b placed in that degree from the stupid truncation at b−1, in a distinguished triangle. A degreewise split short exact sequence of complexes gives the triangle, with the first term transported to the derived single-degree functor.

`isPseudoCoherentFrom_Q_of_bounded` assumes a lower and upper bound on the terms and that each term placed in its own degree is m-pseudo-coherent. The whole complex then has this property in the derived category by induction on the width of the bounds and stability in distinguished triangles. The file also proves the shift rule from (m−j)-pseudo-coherence at degree zero to m-pseudo-coherence at degree j, and compares restriction of a single-degree object with restriction of its module followed by placement in that degree. The complex theorem here requires boundedness on both sides: the module docstring announces the bounded above and locally bounded above cases (Tag 09V7 itself), which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_locally_boundedAbove`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_of_boundedAbove`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_of_locally_boundedAbove`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.

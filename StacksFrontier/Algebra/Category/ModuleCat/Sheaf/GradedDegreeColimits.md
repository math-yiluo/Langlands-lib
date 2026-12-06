# Sheaves of graded algebras and graded right modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedDegreeColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a site. `SheafOfModules.BilinearMap` is a map on local sections, bilinear over `R(U)` and compatible with restrictions, defined on the underlying module presheaves. `zeroBilinear` gives the zero map by taking the zero additive map on each object, with value 0 by `zeroBilinear_app`.

`SheafOfModules.GradedAlgebra` specifies sheaves `A_i` for `i ∈ ℤ`, multiplications `A_i × A_j → A_(i + j)` in this bilinear sense, and a global unit in `A₀`, with associativity and the two unit laws on sections. `SheafOfModules.GradedModule` specifies sheaves `M_n` with a right action `M_n × A_i → M_(n + i)` that is biadditive, separately R-linear, restriction-compatible, associative, and unital. The associativity and unit equations compare sections after the necessary identifications of degrees, expressed by heterogeneous equality.

The base ring sheaf is not assumed commutative, but separate scalar linearity forces commutators of two local scalars to annihilate values of the multiplication and action: expand the value on two scaled arguments in both orders. These declarations specify the graded objects only. The module docstring also announces homomorphisms of graded modules, their preadditive category and the degree-n component functor with its colimit results; none of these is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQW](https://stacks.math.columbia.edu/tag/0FQW) | `GradedAlgebra` | sheaves of graded algebras, over a sheaf of rings on an arbitrary site |
| [0FQZ](https://stacks.math.columbia.edu/tag/0FQZ) | `GradedModule` | right graded modules, over a sheaf of rings on an arbitrary site |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedDegreeColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 22 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

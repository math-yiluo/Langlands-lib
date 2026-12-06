# Homotopy uniqueness out of an injective resolution

Module `StacksFrontier.CategoryTheory.Abelian.InjectiveResolution.DescHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be an injective resolution of `Y` in an abelian category and `K : CochainComplex C ℕ` any complex with injective objects. `descHomotopyZero'` null-homotopes a map `f : I.cocomplex ⟶ K` with `I.ι ≫ f = 0`; its components (`descHomotopyZeroZero'`, `descHomotopyZeroOne'`, `descHomotopyZeroSucc'`) are built inductively from exactness of `I.cocomplex` and injectivity of the `K.X n`. `descHomotopy'` applies this to `g - h` for two maps with `I.ι ≫ g = I.ι ≫ h`. By `ι_comp_ext`, that agreement need only be tested in degree zero.

`homologyMap_mapHomologicalComplex_map_eq`: for any additive functor `F` to an abelian category, such `g` and `h` induce equal maps on the homology of the image complexes, since `F` sends the homotopy to a homotopy. `K` need not itself resolve an object.

The module docstring also announces that the two maps become equal in the homotopy category; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/InjectiveResolution/DescHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.InjectiveResolution.quotient_map_eq`, `CategoryTheory.InjectiveResolution.quotient_map_mapHomologicalComplex_map_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

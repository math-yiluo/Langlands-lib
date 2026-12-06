# Restriction of finite presentations and generators to slice sites

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a site (C, J) and x an object of C. Restriction of sheaves of R-modules to the slice over x preserves epimorphisms and finite coproducts, without assuming binary products on C.

## Main definitions and results

`Stacks.SheafOfModules.SliceFinite.additive_overFunctor` makes restriction additive, which yields `preservesColimitsOfShape_discrete_overFunctor` for finite discrete diagrams. `unitOverIso` identifies the restricted unit with the unit on the slice; `freeOverIso` then identifies the restriction of a finite free sheaf with the finite free sheaf on the slice. Separately, `epi_overFunctor_map` uses local surjectivity of epimorphisms and its preservation by restriction.

`sliceGenerators` transports finite generating sections by restricting the generating epimorphism and composing with the finite free comparison. `sliceKernelIso` compares the restricted kernel with the kernel of that new epimorphism, using preservation of limits and invariance under precomposition by an isomorphism. This gives `slicePresentation` with the same finite numbers of generators and relations. Applying it over the covering family consisting of all objects gives `quasicoherentDataOfPresentation` and proves `isFinitePresentation_of_presentation`: a finite global presentation implies finite presentation.

For an epimorphism out of a finite type sheaf, `localGeneratorsDataOfEpi` takes the images of the local generators on the same cover. This proves `isFiniteType_of_epi` for the quotient.

## Watch for

Modules are taken in the universe of the ring sheaf. `epi_overFunctor_map` assumes `HasSheafify` and `WEqualsLocallyBijective` for abelian groups on the site; the later results assume them on every slice site `J.over X` as well. The module docstring also announces the transport of these hypotheses to iterated slices and Tag 01BP for kernels; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceRestrictionFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 16 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

# Construction of the internal Hom complex on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf Rc of commutative rings on a space X in `TopCat.{u}`, `ringedSite Rc` reads (X, Rc) as a ringed site: the opens of X with the open-cover topology. `ofSite` turns a site-level realization of the internal Hom complex of two complexes of 𝒪_X-modules into a space-level `SheafHomComplex`, using that composed inclusions of opens give the transitive inclusion.

`sheafHomComplexConstruction` applies this to the site-level construction, giving a realization for every pair (K, I) with induced maps and their identity and composition laws. `sheafHomComplex` (Tag 0A8K) is the resulting complex SheafHom•(K, I), whose sections over U are the Hom complex Hom•(K|_U, I|_U), and `sheafHomComplexMap g f` the map induced by g : K' ⟶ K and f : I' ⟶ I. `sheafHomComplexMap_isInduced` states that on sections over every open it sends a cochain z to g ≫ z ≫ f.

The module docstring also announces that the induced map is a quasi-isomorphism when g and f are and the complexes in the covariant variable are K-injective (Tag 0A8S); the file does not prove it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A8K](https://stacks.math.columbia.edu/tag/0A8K) | `sheafHomComplex` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HomComplexAndStrictPerfection/InternalHomComplexQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.sheafHomComplexMap_comp`, `Stacks.SheafOfModules.sheafHomComplexMap_id`, `Stacks.SheafOfModules.sheafHomComplexMap_quasiIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

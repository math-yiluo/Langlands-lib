# Derived internal Hom on a ringed space commutes with restriction to an open

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedRestrictionToOpens`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`) and U an open of X. The variable block asks for sheafification of abelian sheaves for the open-cover topology of X and for its restriction to the opens contained in U, and, as instance hypotheses, that the restriction functor `SheafOfModules.overFunctor` from 𝒪_X-modules to modules on the slice site X/U preserves finite limits and finite colimits.

`derivedRestrict Rc U` is restriction D(𝒪_X) → D(𝒪_X|_U), induced by this exact functor on derived categories. `derivedSheafHomRestrictionIso` (Tag 08DL) is, for K and L in D(𝒪_X), the isomorphism

RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U),

the right side being the derived internal Hom of the ringed site X/U. It is the ringed-site isomorphism `RingedSite.derivedHomRestriction` (Tag 08JB) read on the site of opens `ringedSite Rc`.

Restriction is to the slice site of opens contained in U, not to the open subspace U with its own topology. The module docstring also announces the naturality of the isomorphism, its chain-level description and the comparison with the open-subspace model; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DL](https://stacks.math.columbia.edu/tag/08DL) | `derivedSheafHomRestrictionIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedRestrictionToOpens.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 2 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

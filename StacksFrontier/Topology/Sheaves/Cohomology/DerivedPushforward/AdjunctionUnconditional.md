# The derived pullback–pushforward adjunction on ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`). The file proves that degreewise pullback f^* carries quasi-isomorphisms between K-flat complexes of 𝒪_Y-modules to isomorphisms of D(𝒪_X). This completes the K-flat resolving datum for f^*, so that the derived pullback Lf^* exists and is left adjoint to the derived pushforward Rf_* for every f, at arbitrary models `HasDerivedCategory` of the two derived categories.

## Main results

- `CochainComplex.StacksKFlat.acyclic_extendScalarsLarge_of_kFlat_of_acyclic`: for any ring map φ : R →+* S of commutative rings and a complex C of R-modules that is K-flat and acyclic, the complex S ⊗_R C is acyclic. No hypothesis on φ is needed. It is the acyclicity of Tot(G ⊗_S (S ⊗_R C)) for every complex G, applied to the unit complex.
- `acyclic_extendStalk`: the same statement for extension of scalars between stalk rings of sheaves of commutative rings on topological spaces.
- `acyclic_pullback_of_kFlat_of_acyclic`: f^* carries an acyclic K-flat complex of 𝒪_Y-modules to an acyclic complex. Acyclicity is tested on stalks; the stalk of f^*K at x is an extension of scalars of the stalk of K at f(x) along the germ map (Tag 0098), and that stalk is K-flat by the stalk criterion (Tag 06YB).
- `pullbackInvertsQuasiIso_isKFlat`: `PullbackInvertsQuasiIso f (IsKFlat Y)`. A quasi-isomorphism s between K-flat complexes has an acyclic cone, K-flat by two-out-of-three (Tag 06Y2); f^* is triangulated on homotopy categories, so f^*s has an acyclic cone and is a quasi-isomorphism.
- `hasLeftDerivedFunctor_pullbackOnHomotopy`: an instance, Lf^* exists (Tag 06YJ), from the K-flat resolutions `hasResolutions_isKFlat` and the previous result.
- `derivedAdjunction`: the adjunction Lf^* ⊣ Rf_* between `derivedPullback f` and `derivedPushforward f` (Tag 079W), with no hypothesis beyond f; `derivedAdjunction_counit_fac` relates its counit, through the comparison maps of Lf^* and Rf_*, to the counit of the adjunction K(f^*) ⊣ K(f_*) on homotopy categories.

Both adjunction statements are `derivedPullbackPushforwardAdjunction` and its counit formula at the K-flat datum.

## Watch for

The module docstring also announces a unit formula for the adjunction, which the file does not contain. The derived categories are instance arguments with independent universes, so the statements apply at any model.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079W](https://stacks.math.columbia.edu/tag/079W) | `derivedAdjunction` | derived adjunction |
| [079W](https://stacks.math.columbia.edu/tag/079W) | `derivedAdjunction_counit_fac` | canonical counit |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 2.3.7 | `derivedAdjunction` | ringed spaces case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/AdjunctionUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_unit_fac`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.acyclic_extendScalarsLarge_of_kFlat_of_acyclic` is `CochainComplex.StacksKFlat.acyclic_extendScalarsLarge_of_kFlat_of_acyclic` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.

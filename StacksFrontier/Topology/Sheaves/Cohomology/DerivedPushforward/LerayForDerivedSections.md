# Derived sections of an unbounded derived pushforward

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.LerayForDerivedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`) and V an open subset of Y, with standard models of the derived categories (a local instance). The file proves that RΓ(V, -) ∘ Rf_* and RΓ(f⁻¹V, -) agree as functors D(𝒪_X) ⥤ D(Γ(V, 𝒪_Y)), with no hypothesis on f.

## Main definitions and results

- `sectionsOverOpen X U`: sections over an open U, as Γ(U, 𝒪_X)-modules; `preimageSections f V`: sections over f⁻¹V, as Γ(V, 𝒪_Y)-modules by restriction of scalars along f^♯. Both are additive (instances).
- `moduleSheaves_hasPointwiseRightDerivedFunctor` and `moduleSheaves_hasRightDerivedFunctor`: every functor from the homotopy category K(𝒪_Z) of a ringed space Z to a category H with `H : Type (u + 1)` and morphisms in `Type (u + 1)` has a (pointwise) right derived functor, computed by K-injective resolutions (Tag 079P). These instances are why no derived functor below carries a hypothesis.
- `derivedSectionsOverOpen` (RΓ(U, -)) and `derivedPreimageSections` (RΓ(f⁻¹V, -)), the total right derived functors of `homotopySectionsOverOpen` and `homotopyPreimageSections`, with their units `derivedSectionsOverOpenUnit` and `derivedPreimageSectionsUnit`.
- `pushforwardPreimageSectionsIso`: Γ(V, f_*ℱ) = Γ(f⁻¹V, ℱ) as Γ(V, 𝒪_Y)-modules; it is the identity.
- `lerayUnit`: the transformation from termwise sections over f⁻¹V to `Qh ⋙ (Rf_* ⋙ RΓ(V, -))` built from that identification and the units of RΓ(V, -) and Rf_*; `lerayComparison`: the induced map RΓ(f⁻¹V, -) ⟶ Rf_* ⋙ RΓ(V, -).
- `isIso_lerayComparison`: the comparison is an isomorphism (Tag 0D5W, over an open); `derivedSectionsPushforwardIso` is the isomorphism Rf_* ⋙ RΓ(V, -) ≅ RΓ(f⁻¹V, -).

## Proof

It suffices that `lerayUnit` is invertible at K-injective complexes ℐ, and there everything reduces to invertibility of the unit of RΓ(V, -) at f_*ℐ. For this, Γ(V, -) is written as pushforward along the map from Y to the Sierpiński space classifying V, followed by sections over its open point, which is exact. The composition formula for derived pushforward (`pushforwardComputesDerived`, Tag 0D5T) then gives the invertibility. Pushforward does not preserve K-injectivity in general, so this route is needed. The construction is in private declarations.

## Watch for

The module docstring announces the characterization of the comparison by its composite with the unit and the case of global sections; neither is in the file, though the latter is the case V = ⊤ of `isIso_lerayComparison`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D5W](https://stacks.math.columbia.edu/tag/0D5W) | `isIso_lerayComparison` | over an open |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/LerayForDerivedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 37 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedSectionsLeray.isIso_lerayComparison_top`, `Stacks.Cohomology.DerivedSectionsLeray.isIso_lerayComparison_top_and_forall_open`, `Stacks.Cohomology.DerivedSectionsLeray.lerayComparison_ext`, `Stacks.Cohomology.DerivedSectionsLeray.lerayComparison_fac`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

# The relative Mayer–Vietoris triangle in the unbounded derived category

Module `StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.UnboundedDerivedPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces and iU : U → X, iV : V → X, iW : W → X morphisms (one universe throughout; D(−) is the unbounded derived category of modules). `restrictedPushforwardAlong f i` is the functor i^* ⋙ (i ≫ f)_* on modules, and for an additive functor F, `homotopyToDerived F` applies F degreewise on the homotopy category and then localizes. A right derived functor of F means here one of `homotopyToDerived F` with respect to quasi-isomorphisms.

## Main definitions and results

Fix a relative Mayer–Vietoris sequence S of higher direct images for f, iU, iV, iW (a `RelativeMayerVietorisSequence`), and functors Rf, RU, RV, RUV : D(𝒪_X) → D(𝒪_Y) with transformations af, aU, aV, aUV making them right derived functors of f_* and of `restrictedPushforwardAlong` for iU, iV and iW.

- `pushforwardRestrictFst`, `pushforwardRestrictSnd` : Rf → RU, Rf → RV and `pushforwardDiffFst`, `pushforwardDiffSnd` : RU → RUV, RV → RUV are the natural transformations induced by the components of the degree-zero maps of S.
- `pushforwardDelta` : RUV → Rf ⋙ [1] is the connecting map.
- `pushforwardTriangle` is, at an object E of D(𝒪_X), the triangle Rf(E) → RU(E) ⊞ RV(E) → RUV(E) → Rf(E)[1]; `pushforwardTriangle_obj₁`, `pushforwardTriangle_obj₂` and `pushforwardTriangle_obj₃` record its vertices.
- `pushforwardTriangle_distinguished`: this triangle is distinguished for every E.

On an injective module the degree-zero part of S is short exact: exactness on the left and in the middle are fields of S, and surjectivity on the right follows from R¹f_* vanishing on injectives. Applied to the functorial K-injective resolution, whose terms are injective, the three functors give a degreewise short exact sequence of complexes on Y, hence a distinguished triangle whose connecting map is natural in the complex. This connecting map descends through the universal property of RUV to `pushforwardDelta`, and on a K-injective complex the comparison maps to Rf, RU, RV and RUV are isomorphisms, which identifies the two triangles.

## Watch for

The theorem takes the sequence S as a hypothesis and puts no condition on iU, iV, iW; the open immersions and the cover enter only through the existence of S. The maps of the triangle are those induced by S, and nothing in the file identifies them for a particular S. Functoriality in E is the naturality of the five maps; there is no statement about morphisms of triangles. The module docstrings announce Tag 08HZ as a single theorem, further definitions, and an identification of the maps for the canonical sequence; the file contains none of these.

The docstrings cite Tags 08HZ, 01EC and 079P; no declaration carries a tag.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/UnboundedDerivedPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 68 declarations of the source file 53 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

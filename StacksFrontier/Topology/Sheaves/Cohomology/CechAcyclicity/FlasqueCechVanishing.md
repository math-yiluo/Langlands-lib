# Čech acyclicity of flasque sheaves

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.FlasqueCechVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Flasque sheaves have zero Čech cohomology in positive degrees, by way of a relative vanishing theorem that uses flasqueness only through two extension properties of sections.

## Main definitions and results

Let X be a topological space, U : ι → Opens X a family of opens and F a sheaf of abelian groups on X. In `Stacks.Cohomology.FlasqueCech`, `shrink P Z` is the presheaf W ↦ P(W ∩ Z), and `relComplex U P Z` is Mathlib's Čech complex `cechComplexFunctor` of U with coefficients in it. A `RelCochain U P q Z` has components `rcomp` in P(U_y ∩ Z) for the tuples y, and `rd` is its differential; `res_rcomp_of_rd_eq_zero` is the cocycle identity for tuples with a prefixed index.

For a class `Cls` of opens, `Vanishing U F Cls q` says that every relative cocycle of degree q + 1 over an open Z in `Cls` is a coboundary, and `CocycleExt U F Cls q` says that a relative cocycle of degree q over Z' is the restriction of one over Z whenever Z' ≤ Z are in `Cls`. `Extends U F Cls` asks, for Z and Z' in `Cls`, that sections of F over U_y ∩ Z' extend to U_y ∩ Z, and sections over ⋃ᵢ (U_i ∩ Z') to (⋃ᵢ U_i) ∩ Z, when these opens are nested. `vanishing` proves `Vanishing U F Cls q` for every q from `Extends U F Cls` and the closure of `Cls` under Z ↦ Z ∩ U_α (`hinf`) and under Z ↦ Z ∩ `part U A`, the union of the U_i with i ∈ A (`hpart`). For flasque F, `extends_of_isFlasque` gives `Extends` for every class, and `vanishing_isFlasque` is the case of the class of all opens.

`isZero_cechComplex_homology_of_isFlasque` (Tag 09SZ) states that for a flasque sheaf F, an open V with V = ⋃ᵢ U_i and p > 0, the homology in degree p of `(cechComplexFunctor U).obj F.obj` is zero. It follows from `vanishing_isFlasque` at Z = X through `shrinkTopIso`.

`cocycleExt_zero` glues a cocycle of degree 0 and extends the glued section; `cocycleExt_succ` gets `CocycleExt` in degree q + 1 from `Vanishing` in degree q by extending a primitive componentwise. `vanishing_of_cocycleExt` applies Zorn's lemma to the `PartialPrimitive`s, primitives defined over Z ∩ `part U A`: chains glue (`PartialPrimitive.exists_ub`), and a maximal one misses no index: over Z ∩ U_α the cocycle identity gives a second primitive, which glues with it once their difference, a cocycle of degree q on the overlap, is extended.

## Watch for

- The covering hypothesis `hU` is kept from the tag but not used.
- ι and the coefficient groups share a universe, independent of that of X.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09SZ](https://stacks.math.columbia.edu/tag/09SZ) | `isZero_cechComplex_homology_of_isFlasque` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasqueCechVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.

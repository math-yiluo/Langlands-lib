# A chain homotopy for the ordered Čech comparison

Module `StacksFrontier.Topology.Sheaves.Cohomology.Cech.ChainHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be a linearly ordered set, U : I → Opens X a family of opens of a topological space and F a presheaf of abelian groups on X; the family need not be a covering. In `Stacks.Cech.ChainHomotopy` the file constructs maps h : Č^{p+1}(U, F) → Č^p(U, F) with h d + d h = id − c ∘ π, where π restricts a cochain to strictly increasing tuples and c extends an ordered cochain by signed sorting.

## Main definitions and results

For an open V, `SupportedChain U V p` is the free abelian group on the tuples t : Fin (p + 1) → I with V ≤ U_{t₀} ∩ … ∩ U_{t_p} (`SupportedTuple`). On these chains the file defines `boundary` ∂, the alternating sum of the faces; `projection`, sending an injective tuple t to sgn(σ)·(t ∘ σ) with σ = `Tuple.sort t` and a tuple with a repeated index to 0; `cone U x hx`, prepending an index x with V ≤ U x; and `chainMap`, which for V ≤ W sends chains over W to chains over V. The chain homotopy h = `chainHomotopy` is 0 in degree 0 and sends a tuple t of positive degree to the cone with apex t₀ on t − projection t − h(∂t). `chainHomotopy_identity` proves ∂h + h∂ = id − projection in positive degree.

`chainEval` pairs a cochain s with chains over V, a tuple t going to the restriction of s(t) to V. `cochainHomotopy` is the dual operator: its value at t is the pairing of s, over U_t, with `chainHomotopy` applied to t. `cochainHomotopy_identity` proves h d + d h = id − c ∘ π on cochains of degree p + 1, `comparison_zero` gives c(π s) = s in degree 0, and `cochainHomotopy_zero` says that h vanishes on Č¹.

`eval_boundary` and `eval_projection` show that ∂ and `projection` are dual to the Čech differential and to c ∘ π. The chain identities ∂∂ = 0 (`boundary_boundary`) and ∂ ∘ projection = projection ∘ ∂ (`boundary_projection`) are deduced from `cechD_cechD` and `c_chainMap` by pairing with `probeCochain`, a cochain with values in `probePresheaf` that recovers a chain from its pairings (`eval_probe`). `chainHomotopy_identity` then follows by induction on the degree from `boundary_cone`, ∂(cone x a) = a − cone x (∂a) in positive degree. Since `chainMap` commutes with ∂, `projection`, the cone and `chainHomotopy`, and the pairing is compatible with restriction (`eval_chainMap`), `cochainHomotopy` is dual to `chainHomotopy` (`eval_homotopy`), which carries the chain identity over to cochains.

## Watch for

The module docstring also lists a vanishing result for the sorting projection in high degrees, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Cech/ChainHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 40 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cech.ChainHomotopy.projection_eq_zero`, `Stacks.Cech.ChainHomotopy.projection_idempotent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).

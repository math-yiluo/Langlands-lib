# Sheaf cohomology from Čech vanishing on a basis

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechVanishingCriteria.OnABasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Vanishing of positive Čech cohomology on a cofinal collection of covers gives vanishing of higher sheaf cohomology on the covered basis opens. The file obtains the needed Čech vanishing for the cycle objects of an injective resolution.

## Cochains and cycle objects

In `Stacks.Cohomology.BasisCycles`, a Čech cochain `Cochain Y P q` of a presheaf of abelian groups P for a family of opens Y is handled through its components (`comp`, `mk`, `cochain_ext`) and the differential `dd` (`comp_dd`: the alternating sum of restrictions). `CechSurj Y P q` expresses vanishing in degree q + 1 by requiring every cocycle to be a coboundary (`cechSurj_iff_isZero_homology`). `CechSurjKer T Y dA q` makes the same assertion using cochains whose section components are killed by dA. `cechSurjKer_of_cechSurj` and `cechSurj_of_cechSurjKer` identify this with `CechSurj` for the kernel of dA when the additive coefficient functor T preserves finite limits. `cechSurjKer_of_le` gives Čech vanishing for the m-th cycle object when m ≤ n, from Čech vanishing for the original coefficients and sheaf cohomology vanishing in degrees 1 to n on the tuple intersections, with Čech-acyclic injectives.

## Vanishing theorem

`isZero_Hobj_of_cech_isZero_on_basis` makes the positive right-derived groups of sections over each member of B zero. It assumes `hCovBasis`, putting each cover's union, its members, and the intersection of every nonempty finite tuple of members in B (even when that intersection is empty), `hCovCofinal`, giving a refining cover from the collection, with the same union, for every cover of each member of B, and `hCech`, giving positive-degree Čech vanishing on that collection. `isZero_hgroup_of_cech_isZero_on_basis` specializes this to sheaves of modules over a sheaf of rings R.

The induction in `isZero_Hobj_of_le` uses vanishing through degree n to lift cochains through the resolution on each intersection (`exists_sec_eq_d_of_isZero`). The step `cechSurjKer_succ` corrects each lift by a cochain in the preceding cycle object and uses acyclicity of the injective term. This gives degree-one Čech vanishing for the n-th cycle object, which `isZero_Hobj_succ_of_cech_isZero` turns into vanishing in degree n + 1.

The generic theorem assumes an abelian coefficient category with enough injectives, an additive exact T to abelian sheaves in the universe max u w, the `HasSheafify` and `WEqualsLocallyBijective` instances, and `hacyc : CechAcyclicInjectives T`. This last hypothesis asserts positive Čech vanishing for images of injectives on all families of opens indexed by a type in the universe u of X. The module case proves it (`cechAcyclicInjectives_toSheaf`) via surjective restrictions and flasque vanishing, reindexing by `uliftFamily` to match the coefficient universe. Both statements retain the basis hypothesis `_hB`, which the proof does not use: cofinality supplies the covers.

The module theorem is Tag 01EW; its acyclicity inputs are Tags 01EA and 09SZ.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01EW](https://stacks.math.columbia.edu/tag/01EW) | `isZero_hgroup_of_cech_isZero_on_basis` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.2.1 | `isFlasque_topSheaf` | partial |
| SGA | 4 V 4.6 | `isFlasque_topSheaf` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 59 declarations of the source file 55 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.BasisCycles.comp_add`, `Stacks.Cohomology.BasisCycles.dd_add`, `Stacks.Cohomology.BasisCycles.dd_zero`, `Stacks.Cohomology.BasisCycles.iSup_uliftFamily`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.

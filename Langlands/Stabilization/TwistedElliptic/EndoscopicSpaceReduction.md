# The quasi-split realization of the endoscopic group from its group-theoretic inputs

The module `Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceReduction` proves
`endoscopicSpaceReduction : EndoscopicSpaceReductionStatement`: the three propositions
`TorusRealizationStatement`, `CentralRootKernelStatement` and `CommonTorusComparisonStatement`
of the module `EndoscopicSpaceSteps` imply `EndoscopicSpaceStatement`, the realization of the
endoscopic group in Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), §IV.3 (pp. 516–518). The proof follows Labesse's construction; the three
propositions are hypotheses of the theorem and are not proved in this file.

Throughout, `T` is an endoscopic torus over the number field `F`, `κ` a dual point, and the
system properties `hsys : T.SystemProperties κ` are assumed. The hypotheses `T.Geometric` and
`T.OrbitProperties` of `EndoscopicSpaceStatement` are not used.

## Character values

The section `GeometricRoot` proves four rules for `GeometricRoot.value χ y`, the value of a
geometric character at a geometric point:

* `value_add`, `value_zero`, `value_nsmul`: the value is additive in the character, from
  `comp_groupHom_add` and `comp_groupHom_zero`;
* `value_comp`: `value (geomTorusMap f ≫ χ) y = value χ (onPoints f y)` for a morphism of tori
  `f`. This combines `Lie.characterValue_comp` with `Lie.affineBaseChangeEquiv_target`, which
  says that the identification of `F̄`-points of a group with points of its base change commutes
  with homomorphisms;
* `value_iterate` and `value_sum_range`: iterating `χ ↦ geomTorusMap f ≫ χ` corresponds to
  iterating `onPoints f` on points, and the value of a finite sum of characters is the product
  of the values.

## Twisting central points

`isCentralPoint_onPoints_inv`: for an automorphism `θ` of a connected reductive group, the map
`onPoints θ.inv` preserves central geometric points. It agrees with the multiplicative
equivalence `geomAut θ.symm` (`InnerFormTransport.geomAut_apply`), so it carries a point
commuting with everything (`InnerFormTransport.commute_of_isCentralPoint`) to a point commuting
with everything, which is central (`InnerFormCochain.isCentralPoint_of_commute`).

`incl_onPoints_twist_inv`: from `T.restricts : twistT.hom ≫ R.t = R.t ≫ L.twist.hom` one gets
`twistT.inv ≫ R.t = R.t ≫ L.twist.inv`, hence
`T.incl (onPoints twistT.inv x) = onPoints L.twist.inv (T.incl x)`. By induction
(`iterate_central`), if `T.incl x` is central then so is `T.incl` of every iterate of
`onPoints twistT.inv` at `x`.

## Endoscopic roots at central points

In `endoPair_value`, let `a` be an orbit root and `x` a point of `T` with central image in `L`. The
root `a.α` of `L` and each of its iterates `geomTorusMap twistT.inv ≫ ⋯` take the value `1` at
`x`. By `value_iterate` the value of the `n`-th iterate at `x` is the value of `a.α` at the
`n`-th iterate of `onPoints twistT.inv` at `x`, whose image is central by `iterate_central`,
and `CentralRootKernelStatement` for the maximal torus `T.R.t` of `L` (maximal by
`T.admissible`) applies because `(a.α, _)` is a root–coroot pair of `L` (`a.actual`). The first
of the norm conditions `a.norms` says `geomTorusMap T.norm ≫ a.normRoot = a.rootSum`, the sum of
these iterates over one orbit, so by `value_comp` and `value_sum_range`
`value a.normRoot (T.conorm x) = 1`. The endoscopic root is `a.scale • a.normRoot`, and
`value_nsmul` gives `value a.endoPair.1 (T.conorm x) = 1`. In the notation of
Labesse §II.4 (pp. 493–495), the product of the twisted root values is raised to
the power two in type 2 and one otherwise. The second coordinate of the pair
is the projected coroot. Only the first coordinate enters this calculation.

## The theorem

*Existence.* `TorusRealizationStatement`, applied to the torus of coinvariants `T.coinv`
(`T.torusCoinv`) and the pairs `T.endoPairs κ`, which are reduced and Galois-stable by the first
two clauses of `hsys`, gives a quasi-split group `H` with a maximal torus `i : T.coinv → H` whose
root–coroot pairs are `T.endoPairs κ`. For a point `x` with central image in `L`,
`CentralRootKernelStatement` for `i` reduces the centrality of `i (T.conorm x)` to
showing that every endoscopic root takes value `1` at `T.conorm x`. This follows
from `endoPair_value` and gives the realization.

*Comparison.* For two realizations `A` and `B`, `CommonTorusComparisonStatement` applied to
`A.i` and `B.i`, whose pairs are both `T.endoPairs κ`, gives an isomorphism `e` of the groups
with `e (A.i y) = B.i y` whenever `A.i y` is central. For `y = T.conorm x` with `T.incl x`
central, `A.central` supplies the centrality, so `e` compares `A` and `B` as required by
`Comparable`.

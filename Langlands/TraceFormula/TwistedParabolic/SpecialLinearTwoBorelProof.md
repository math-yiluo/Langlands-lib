# The upper triangular minimal standard parabolic of split SL₂

`Langlands.TraceFormula.TwistedParabolic.specialLinearTwoBorel` and
`Langlands.TraceFormula.TwistedParabolic.specialLinearTwoBorel_via_endpoints` prove
[`SpecialLinearTwoBorelStatement`](SpecialLinearTwoBorelStatement.md) in every universe `u`.
For any field $F$ and any scheme $S$ over $\operatorname{Spec} F$, the points of the
minimal standard parabolic are exactly the points whose matrix under
`SpecialLinear.pointsEquiv` has zero lower-left entry in $\Gamma(S,\mathcal O_S)$.

Write $i$ for `SpecialLinear.FinSucc.diagonalTorus 1` and $\nu$ for
`GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))`.

## `specialLinearTwoBorel`: the simple root and all standard cocharacters

By `mem_standardParabolic`, a point lies in `standardParabolic i ν ∅` exactly when it lies in the dynamic parabolic of $\zeta$ composed with the torus, for every cocharacter $\zeta$ of the torus that is standard for $\nu$ and the empty set of simple roots. The torus has rank one, so every cocharacter $\zeta$ is determined by its coordinate $m\in\mathbb Z$ (`GeneralLinear.cocharacterCoordEquiv (Fin 1) F ζ 0`). The proof goes in four steps, each a lemma in the namespace `Langlands.TraceFormula.TwistedParabolic.SpecialLinearTwoBorel`.

1. **The cocharacter as a matrix** (`comp_inclusion_eq`). Composing $\zeta$ with the torus and the inclusion `SpecialLinear.inclusion (Fin 2)` of SL₂ into GL₂ gives the diagonal cocharacter `GeneralLinear.diagonalCocharacter (Fin 2)` with weights $(m,-m)$, that is, $t\mapsto\mathrm{diag}(t^m,t^{-m})$. Both sides are compared on points (`hom_ext_points`). On the torus side, a point of the rank-one split torus is read off through `splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm`, and the diagonal entries of the torus matrix of a constant family are computed by `torusEntry_const`.

2. **The dynamic parabolic for $m>0$** (`mem_parabolic_iff`). SL₂ is a closed subgroup of GL₂ (`SpecialLinear.isClosedSubgroup_inclusion`). So by `Dynamic.parabolic_eq_comap_of_isClosedSubgroup` the dynamic parabolic of a cocharacter of SL₂ is the pullback of the dynamic parabolic in GL₂ of its composite with the inclusion. By step 1 and `GeneralLinear.parabolic_diagonalCocharacter`, the latter is the block parabolic of the weights $(m,-m)$. By `GeneralLinear.mem_blockParabolic`, it consists of the matrices whose entry $(i,j)$ vanishes whenever the weight of $i$ is less than the weight of $j$. For $m>0$, the only such pair is $(1,0)$. So a point of SL₂ lies in the dynamic parabolic exactly when its lower left entry vanishes.

3. **The simple root** (`rootChar_mem_simpleRelativeRoots`). The upper right root `SpecialLinear.FinSucc.rootChar 1 F 0 1` pairs with $\zeta$ to $2m$ (`latticePairing_rootChar_zero_one`), and so to $2$ with $\nu$. By `exists_coord_of_mem_roots`, every root of the torus is $\pm$ this root. So every root that pairs positively with $\nu$ pairs to exactly $2$ with it (`latticePairing_eq_two_of_mem_positive`). The upper right root is positive. It is not a sum of two positive roots, since such a sum would pair to $4$ with $\nu$. Hence it is simple.

4. **The main theorem** (`specialLinearTwoBorel`).
   - If the point lies in the minimal standard parabolic, apply the defining condition to $\zeta=\nu$ itself. It is standard for the empty set: every simple root is positive for $\nu$, so it pairs positively with $\nu$. Its coordinate is $m=1>0$, so step 2 gives the vanishing of the lower left entry.
   - Conversely, let the lower left entry vanish and let $\zeta$ be standard for the empty set. Then $\zeta$ pairs positively with the simple root of step 3, which is not in the empty set. This pairing is $2m$, so $m>0$, and step 2 puts the point in the dynamic parabolic of $\zeta$.

## `specialLinearTwoBorel_via_endpoints`: the standard parabolic endpoint

The torus is maximal by `isMaximalTorus_diagonalTorus` and split by
`isSplitTorus_diagonalTorus`, hence maximal split. The lemma `weightOne_generic`
uses `GeneralLinear.latticePairing_coord` to identify pairing with $\nu$ with the
single integer coordinate of a character. If it vanishes, injectivity of
`GeneralLinear.characterCoordEquiv` gives the zero character. Every relative root
is nonzero, so $\nu$ is generic. With `SpecialLinear.isConnectedReductive`, the
first equality of [`standardParabolicEndpoints`](../../GroupScheme/Rational/StandardParabolicEndpointsProof.md)
now identifies `standardParabolic i ν ∅` with the dynamic parabolic of $i\circ\nu$.

Let $j$ be the inclusion of $\mathrm{SL}_2$ in $\mathrm{GL}_2$. The lemma
`weightOne_inclusion` computes $j\circ i\circ\nu$ on all test schemes. By
`splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm` a unit $t$ maps to the
one-coordinate tuple $(t^1)$. In `torusMatrix` the product defining each
`torusEntry` has just one factor. The resulting diagonal matrix has entries
$t^{e_a}$, where $e_a$ is `weightCoord 1 a 0`. These weights are $e_0=1$ and
$e_1=-1$.

The inclusion $j$ is closed by `SpecialLinear.isClosedSubgroup_inclusion`.
Thus [`Dynamic.parabolic_eq_comap_of_isClosedSubgroup`](../../GroupScheme/Dynamic/ClosedSubgroup.md)
identifies the dynamic parabolic in $\mathrm{SL}_2$ with the inverse image of
the one in $\mathrm{GL}_2$. By
[`GeneralLinear.parabolic_diagonalCocharacter`](../../GroupScheme/Dynamic/GeneralLinearOrbit.md)
and `GeneralLinear.mem_blockParabolic`, membership requires exactly that each
entry $(a,b)$ with $e_a<e_b$ vanish. Lean checks the four pairs of indices by
`decide`. Only $(1,0)$ satisfies the inequality. `SpecialLinear.pointsEquiv_inclusion`
identifies this entry with the original matrix entry, giving both implications.

This is a direct specialization of the Library's standard and dynamic parabolic
results. The comparison uses global sections over arbitrary test schemes throughout.

Both proofs depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

The computation is the standard description of the Borel subgroup of SL₂ as the parabolic attached to the cocharacter $t\mapsto\mathrm{diag}(t,t^{-1})$ and is not quoted from a source. The Lean route reduces to the GL₂ computation of dynamic parabolics of diagonal cocharacters through the closed embedding of SL₂ into GL₂.

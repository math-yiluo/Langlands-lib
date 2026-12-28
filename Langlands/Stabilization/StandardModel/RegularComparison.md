# Reduction to signed regular averages

This is a conditional reduction for the setting of Arthur, *Unipotent
Automorphic Representations: Global Motivation*, Theorem 8.1 and Lemmas
8.3–8.6. `RegularComparison.reduce` takes `TorusComparisonStatement` and
`RegularComparison.Comparison` as hypotheses and deduces `SigmaStatement`.
The equality in `Comparison` remains a hypothesis.

The two expressions are the connected and twisted averages evaluated in
`WeylDisplacement` and `SliceTrace`. Each includes its own condition on
the restriction of a character to the two-torsion subgroup. The twisted
sign uses the centralizer at a chosen fixed point. For the outer component
case left by `WeylExchange`, it suffices to match the averages for one
choice of torus data on each side, whenever the component has a torsion
element. The two evaluations already hold for arbitrary class enumerations.

`exchange` replaces the representative of the component by the chosen
torsion element and uses those evaluations. If the component has no torsion
element, its relevant transversal is empty. Moreover each regular Weyl
representative has finite order. Some positive power belongs to the torus
by finiteness of the Weyl set, and this power belongs to the finite fixed
subgroup. Thus the connected expression vanishes in that case as well.
This proves `WeylExchange.Exchange` under the stated hypothesis, so
`WeylExchange.reduce` gives the conclusion.

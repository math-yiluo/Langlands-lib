# Cyclic Galois action and the Hasse principle

Let $G$ be a connected reductive group over a number field $F$. Write $A$ for
`DualCentreSha hG`, the localization kernel for the dual centre, and $X$ for
`NumberFieldHasseKernel F G`, the pointed set of everywhere locally trivial
torsor classes. `HasShaOrder hG` compares the order of $A$ with the cardinality
of `ShaOne G`, identified with $X$ by `ShaOne.hasseEquiv`.

## Vanishing of the dual kernel

`shaOrder_of_trivial_dualCentre` proves this order identity whenever $A$ is a
singleton. Choose a z-extension $H\to G$. The inverse of `zExtensionCentreEquiv`
embeds the dual kernel for $H$ into $A$, so it too is a singleton. The derived
group of $H$ is simply connected. Transport that property along the isomorphism
between the two presentations of this derived group to apply
`shaOrder_of_subsingleton_dualCentre` to $H$. Then `shaOrder_iff_zExtension`
gives the result for $G$. Consequently $X$ has cardinality one, which gives
`hasse_of_trivial_dualCentre`.

## Cyclic image on the algebraic fundamental group

Suppose the quotient of the absolute Galois group by the kernel of its action
on $\pi_1(G)$ is cyclic. `kerOneFacts` applied to the chosen finitely generated
module gives vanishing of $A$. The order identity and the Hasse principle now
follow as `shaOrder_of_cyclic_action` and `hasse_of_cyclic_action`. Neither
requires a hypothesis on the derived group. `ShaOne.cyclicCharacters` composes
the comparison with $X$ and a pointed character parametrization supplied by
`HasShaOrder.pointed`. Every class maps to the trivial character by uniqueness
in $X$, as proved in `ShaOne.cyclicCharacters_apply`.

`shaOrder_of_torus_splitting` obtains cyclicity from `cyclic_of_torus_splitting`
when a maximal torus splits over a normal intermediate field with cyclic
automorphism group. `shaOrder_of_trivial_action` handles the trivial action
by observing that the quotient is a singleton.

## Orthogonal models

The geometric odd and even orthogonal results assume an isomorphism over the
algebraic closure with the split odd model or the identity component of the
split even model, respectively. In rank at least two the action is trivial by
`trivial_of_oddOrthogonal` or `trivial_of_evenOrthogonalForm`. In ranks at most
one, conjugacy of maximal split tori identifies the chosen geometric torus with
the diagonal one. The odd case uses `cyclic_of_smallOddOrthogonal` and the even
case applies `cyclic_of_smallTorus` directly to the isomorphism. This proves the
two arithmetic conclusions for geometric forms without requiring a choice of
quadratic form over $F$.

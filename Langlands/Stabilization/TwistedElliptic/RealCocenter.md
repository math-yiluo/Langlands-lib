# Lifting cocenter classes with a condition at the real places

Let $G$ be a connected reductive group over a number field $F$ with simply
connected derived group, and let $q:G\to C$ be its cocenter quotient.
`shaOrder_iff_real_cocenter_lift` gives a criterion for `HasShaOrder`, the
equality of the orders of the Hasse kernel of $G$ and the dual centre
localization kernel. It holds exactly when every everywhere locally trivial
cocycle of $C$ on $\operatorname{Spec}\bar F$ is cohomologous to the image
of a cocycle of $G$ trivial at all real places.

This is a deduction from `shaOrder_iff_surjective_cocenter` and local
vanishing. The forward implication chooses a representative of a preimage
in the Hasse kernel. Conversely, local triviality of the image is invariant
under cohomology. `locallyTrivial_of_real_cocenter` shows that the given
lift is then everywhere locally trivial, so it represents a preimage.

At a complex place the pulled back cover has a section by algebraic
closedness. At a finite place with completion $K$, `completionCoverPoint`
uses a choice of $F$-embedding $\bar F\to\bar K$ to refine the pulled back
cover. For a surjective locally finitely presented morphism of groups with
simply connected kernel, `local_trivial_of_quotient` lifts a trivialization
of the quotient over $\bar K$, twists into the kernel, and descends
triviality along the refinement. The kernel for $q_K$ identifies with the
base change of the derived group.

The local step `local_trivial_of_simplyConnected` passes from the
algebraic-closure cocycle to its smooth torsor. A finite Galois point yields
a cocycle to which `localSimplyConnectedCocycleVanishing` applies. Its
triviality gives a section of the torsor and hence triviality of the
original cocycle.

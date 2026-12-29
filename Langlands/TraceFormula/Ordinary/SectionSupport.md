# Finite support of the inducing sum

Fix an ambient Levi $N$, an inducing Levi $M\leq N$ and a radius $t$. For a section family `A`, the condition `CompactModel` asks for compatible infinite compacts, for the action of each norm-one Hecke test to take values in the subspace of sections, and for evaluation on the ambient compact to determine a section. These hypotheses concern the full discrete inducing spectrum at the radius, including the classes with the wrong character on the centre.

Under `DiscreteComponent.FiniteProfiles` on $M$, `CompactModel.finite_action` gives a finite set of discrete classes containing the support of a fixed test action simultaneously for all relative twists. The proof applies `TestCompacts.exists_profileBound` to the test, `InducingSections.visible` to each nonzero action and `DiscreteComponent.finite_visible` to the resulting common profile. Pulling the finite set back along the injection of selected spherical classes proves `finite_level` for the lift of a level test.

`CompactModel.summable` allows any replacement of the weights on spherical classes. Outside the same finite set the action, its composition with the weight, the trace and hence the integrated contribution all vanish. Restricting this argument to the excluded central characters yields `ChamberFactorization.complement`. Summability here is over the discrete labels. Integrability in the twist variable still requires separate estimates.

These are internal support arguments for central projection and regrouping of the inducing terms in Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15).

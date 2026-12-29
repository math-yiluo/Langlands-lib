# Rational representatives of simply connected adelic cocycles

Let $G$ be a simply connected semisimple group over a number field $F$
with adele ring $A$, and let $L/F$ be finite. Suppose $\zeta$ is a cocycle
for $G_A$ on the pullback of $\operatorname{Spec} L$ to $\operatorname{Spec} A$.
Then `exists_rational_cocycle` gives a finite extension $E/F$, an
$F$-embedding $L\to E$, and a cocycle $\xi$ for $G$ on
$\operatorname{Spec} E$ whose adelic base change is cohomologous to the
refinement of $\zeta$. This degree-one result is motivated by the change
of representative in Labesse, *Stable twisted trace formula: elliptic
terms*, IV.2, Theorem IV.2.2, pp. 513–515. It concerns genuine cocycles.
A cochain with nontrivial central defect requires a separate argument.

## Comparing a given rational cocycle

`realComponents` uses `restrictVia` to evaluate an adelic cocycle at every
real place on the direct pullback of the original cover. The base maps
agree because the projection of a diagonal adele is the usual embedding
in the completion.

`cohomologous_of_real` compares a rational cocycle and an adelic one on
the cover from the same field extension, which in this step may even be
infinite. Descend the inner twist by the rational cocycle using
`Cocycle.innerTwist`. It is simply connected, since over the extension it
is isomorphic to the original group and `isSimplyConnected_fieldExtension_iff`
detects simple connectedness there. In the adelic base change of the twist,
the difference cocycle is trivial at every real place by the assumed
cohomology relations. Indeed, `restrictVia_baseChangePullback` identifies
the components of the global cocycle, and `cohomologous_of_restrictVia`
returns the comparison to the iterated pullbacks. Apply
`isTrivial_of_real_of_simplyConnected` to the difference and use the
inner twist criterion for cohomology.

## Finding the rational cocycle

Apply `simplyConnectedRealPlacesSurjectivity` to `realComponents` on the
cover from $L$. The resulting rational cocycle over $E$ agrees at each
real place with the refined adelic one by `restrictVia_refine`. The
comparison just proved now gives the adelic cohomology relation.

# Stable comparison on the locus admitting special prenorms

`SpecialPrenormComparisonStatement` separates the comparison in Labesse,
*Stable twisted trace formula: elliptic terms* (2004), III.4.9 (p. 509),
from the existence of a representative. This formulation is derived from
the common transporter in III.3.3 (p. 501), the comparison for ordinary
prenorms in III.3.6 (p. 502), and the inner action and uniqueness in
III.4.3–4 (p. 504). It has four parts for a fixed twisted inner form.

1. If $p\theta$ and $s\theta$ are stably conjugate, every special prenorm
   point $q$ of $p\theta$ is a special prenorm point of $s\theta$. One can
   change the transporter while retaining $q$. This retains the predicate
   `QuasiSplitI q` whenever it holds.
2. Given any special prenorm points $q,r$ of $p\theta,s\theta$, stable
   conjugacy of the rational points is equivalent to stable conjugacy of
   the special points. The special pairs witnessing the latter may differ
   from those realizing the prenorms.
3. For quasi-semisimple $p\theta,s\theta$, `HaveEquivalentSpecialPrenorms`
   holds exactly when they are stably conjugate **and** $p\theta$ admits
   a special prenorm. Part 1 accounts for existence at the second point.
4. At an individual point the full `SpecialPrenormConclusion` is equivalent
   to existence of a special prenorm $q$ with `QuasiSplitI q`. This follows
   from the inner descent result `specialInner` for every special pair that
   is a prenorm.

Parts 1, 2 and 4 need no separate quasi-semisimplicity hypothesis. The
statement imposes no existence condition on all singular points. On the
strongly regular locus `regularPrenorm` supplies the full conclusion.
Ordinary prenorm existence in III.3.4 and comparison in III.3.6 remain
independent of specialness.

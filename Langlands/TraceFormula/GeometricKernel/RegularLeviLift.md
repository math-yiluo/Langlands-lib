# Levi representatives for incident regular flags

For a standard twisted parabolic with Levi $M$ and radical $N$, the set
`incidentFlags` consists of the rational left cosets whose representative
$x$ satisfies $x s \theta(x)^{-1}\in P(F)$. Here $s$ is a regular point
in the sense of `Endoscopy.SimultaneousTransfer.Regular`. The rational
subgroups in this calculation are viewed in the adelic group.

`existsUnique_regularLeviConjugator` proves that for $e$ in this parabolic
and in the regular class, exactly one $u\in N(F)$ has
$u e \theta(u)^{-1}\in M(F)$. This is a consequence of the rational row
parametrization `exists_parabolicRows`. Write $e=n m$. By
`mem_class_radical_mul`, $m$ is still in the regular class. The centralizer
condition supplied by `exists_part_regularClass` makes the radical action
at the identity bijective by `bijective_radicalAction`. Inverting that map
at $n$ gives $u$ with $e=u^{-1}m\theta(u)$. For any other solution, the
uniqueness of both coordinates of the parabolic row first recovers $m$ and
the radical coordinate, and injectivity of the action then recovers $u$.

Applying this to $e=x s \theta(x)^{-1}$ gives the representative $u x$
of the same flag. `flagLift` chooses a representative satisfying these two
properties as recorded in `flagLift_spec`. The uniqueness above concerns
the adjustment by $N(F)$ for fixed $x$.

`flagWeight_eq_levi_sum` absorbs the incidence indicator into the subtype
of flags using `tsum_subtype`. The cutoff at each incident flag is unchanged
when one uses its Levi representative, by `twistedTauHat_mul_left`. This is
a pointwise reindexing of the signed flag weight. It uses no interchange of
a sum with a centralizer integral.

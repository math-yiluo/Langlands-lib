# Proof of twisted orbital finiteness by averaging

`twistedOrbitAveraging` proves `TwistedOrbitAveragingStatement`. Write
$y^g$ for `C.conj g y`. The proof first constructs a conjugation-invariant
measure on the orbit of $p$ and then accounts for all the cosets of the
specified subgroup $Z$ in the stabilizer.

## Averaging with compact control

`TwistedAveraging.average` adapts the modular averaging argument of
`Endoscopy.Tempered.OrbitConvergenceProof`. Choose a continuous nonnegative
function $\rho$ normalized to have integral one along each $Qg$, using the
inverse of left Haar measure on $Q$. The support condition from
`exists_continuous_isNormalizingFunction` bounds the points of $QK$ where
$\rho$ is nonzero inside a compact set whenever $K$ is compact. The measure
$\rho\,dg$ is nonzero by continuity and normalization.

Push $(\rho\,dg)\times\sigma$ forward by $(g,y)\mapsto y^g$, obtaining $M$.
This measure is nonzero and carried by the ambient orbit. Given a compact
set $S$, choose $K$ with $p^g\in S$ implying $g\in QK$. For $y=p^q$ with
$q\in Q$, the condition $y^g\in S$ implies $qg\in QK$ and hence $g\in QK$.
Where $\rho(g)\ne 0$ this confines $g$ to a compact set $L$. Then
$y=(y^g)^{g^{-1}}$ belongs to the compact image of $L^{-1}\times S$.
Thus $M(S)$ is bounded by the measure of a compact rectangle.

For a measurable nonnegative test $f$, put
$\phi(g)=\int f(y^g)\,d\sigma(y)$. The assumed covariance gives
$\phi(qg)=\Delta_Q(q)\phi(g)$. The theorem
`lintegral_modularEquivariant_mul_right` makes the integral of $\rho(g)\phi(g)$
against $dg$ unchanged when $\phi(g)$ is replaced by $\phi(gk)$. This proves
conjugation invariance of $M$.

## The finite fibers

Put $H=G_p$. Choose measurable representatives $r(y)$ by
`Global.WeilSiegel.exists_measurable_orbit_section`, so $p^{r(y)}=y$ on the
orbit. In `finite_lift` form the measure $N$ on $Z\backslash G$ by summing
the images of $M$ under $y\mapsto Z h r(y)$ for $Zh\in Z\backslash H$.
The sum is finite. Each term projects back to $M$ under the orbit map, so
$N$ is nonzero and finite over every compact subset of $Y$. Continuity of
the orbit map gives finiteness on compact subsets of $Z\backslash G$ as well.

For right translation by $g$, the representatives $r(y)g$ and $r(y^g)$
differ by left multiplication by an element of $H$. The lemma `sum_fiber`
reindexes the sum by right translation on $Z\backslash H$. Together with
invariance of $M$ this proves right invariance of $N$. Finally,
`exists_pos_smul_eq_of_rightInvariant_quotient` identifies the given compatible
quotient measure with a positive real multiple of $N$, preserving the
finiteness over compact sets.

# Character evaluation along a special orbit

`specialOrbitCharacter` proves `SpecialOrbitCharacterStatement` from
[SpecialOrbitalReduction](SpecialOrbitalReduction.md). The character
factor occurs in the special orbital integral of J.-P. Labesse,
*Stable twisted trace formula: elliptic terms* (2004), §V.3, pp. 525–526.
The proof derives continuity directly on the adelic points of the inner
form $B=Y.B$ for every admissible starting representative $x$.

## Change of the representing triple

Fix a translator $g$ and let $a(g)$ be the special coset represented by
$Y.\mathrm{acts}(x,g)$. The assumed descent `P.Descent D` gives a
factorization $A$ at this particular representative which computes the
relative class of $a(g)$. Use its lift $U=A.U$ in the neighbourhood
lemma [SpecialOrbitLifts](SpecialOrbitLifts.md).

For a small increment $k$ this supplies $X$ and $s$ such that
$Y.\mathrm{wide}(k)=\pi(X)t(s)$ and
$X\,{}^{t(s)}U_\sigma=U_\sigma\sigma(X)$ on the cover. Here $\pi$
and $t$ are the cover and torus maps into the enlargement. Write $X_A$
and $t_A$ for the original factors. In `Factorization.represents_acts`
the new factors are

$$
 X_A Z,\quad t_A s,\qquad Z={}^{t(t_A)}X.
$$

`discrepancy_acts` leaves the discrepancy unchanged, so the old stable
equation still holds. For the ambient equation the calculation follows
`Enlargement.represents_translate` in
[SpecialBracketReductionProof](SpecialBracketReductionProof.md). If
$w_\sigma$ is the old ambient cochain and $Q={}^{t(t_A)}\sigma(X)$,
`residual_mul_action` and uniqueness of lifted conjugation identify the
extra conjugated factor with
$R.\mathrm{tsc}(w_\sigma)Q R.\mathrm{tsc}(w_\sigma)^{-1}$. The equation
for $X$ above cancels $Q$ in the new ambient equation. Thus the same
$w$ works, as does the old stable cochain $d$.

The new triple is the old triple times the projection of
$(1,1,v(s))$, where $v=P.v$ maps the enlarged torus to $R.V$.
Multiplicativity of the class map gives the old class times
`R.tori.classEdge` of $v(s)$. Uniqueness of the image in `P.Descent D`
identifies this value with `P.classOf D` of the translated coset.

## Continuity

For any neighbourhood of the old class, continuity of the adelic torus
map, `continuous_classEdge` and multiplication gives a neighbourhood
$W$ of the torus identity on which the class product lies in that
neighbourhood. Apply the small representative lemma with this $W$ to
$k=g^{-1}h$ as $h$ tends to $g$. The action law identifies the translated
coset with $a(h)$. This proves `Inner.continuous_orbit_class`. Composing
with the continuous character $\kappa$ proves the statement. The
argument uses neither a rational prenorm nor any convergence assertion
for the orbital integral.

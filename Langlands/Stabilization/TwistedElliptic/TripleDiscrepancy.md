# Special cochains and the target-side discrepancy

`AdmissibleTriple.identifies_iff_discrepancy` isolates the descent condition in
J.-P. Labesse, *Stable twisted trace formula: elliptic terms* (2004), III.3.5
(p. 502), III.4.4 (p. 504) and IV.3.4 (p. 519). It assumes the stable
centralizer criterion for a normalizer stated in
[EndoscopicIndexReduction](EndoscopicIndexReduction.md). Fix a conjugator
$x$ carrying $q$ to $r$ by right twisted conjugation and inducing the
prescribed torus comparison $w$ by $x^{-1}$.

For each $\sigma$ write the two special cochains as $ca$ and $db$ with $c\in I_q$ and $d\in I_r$. Specialness allows the factors $c,d$ to be chosen so the remaining factors centralize the respective stable centralizers. The torus centralizer lemma places $a,b$ in the prescribed tori. Since $c,d$ fix the points, the descent equations now involve only $a,b$ and the common central twist.

Put $s=x^{-1}a\sigma(x)b^{-1}$. The descent equations imply that $s$ fixes $r$ by twisted conjugation. Indeed, applying $x^{-1}$ first returns to $q$, and applying $a$ and $\sigma(x)$ then gives the translate of $r$ by $b$, after cancellation of the common central factor. The original cochain expression is

$$x(db)\sigma(x)^{-1}(ca)^{-1}=(xdx^{-1})(xsx^{-1})^{-1}c^{-1}.$$

Thus its membership in $I_q$ is equivalent to $s\in I_r$. On coinvariants
the toral factors act trivially. If $\sigma_U,\sigma_V$ denote the two
Galois actions, $\sigma(x)$ induces $\sigma_U w^{-1}\sigma_V^{-1}$.
Consequently $s$ induces $w\sigma_U w^{-1}\sigma_V^{-1}$, precisely
`PreIndex.discrepancy`. The criterion applied at $r$ finishes the argument
for each $\sigma$. In the reverse implication specialness supplies the two
initial cochains.

# Correcting an adelic cocycle on the simply connected cover

Let $p:C\to G$ be the simply connected derived cover of a connected reductive
group over a number field $F$, composed with the inclusion into $G$. Write
$B=\bar F\otimes_F\mathbb A_F$ and use $\Delta$ for extension from $\bar F$
to $B$. The lemma `InnerImage.correction` starts with a locally constant
crossed cocycle $m$ in $C(B)$ and $x\in G(B)$ satisfying
$$p(m_\sigma)=x\,\sigma(x)^{-1}.$$
It gives $v\in C(B)$, $a\in G(\bar F)$ and $g\in G(\mathbb A_F)$ with
$$p(v)x=\Delta(a)g,\qquad v m_\sigma\sigma(v)^{-1}\in\Delta C(\bar F).$$
Here and below we suppress extension of adelic points to $B$.

First apply `Adelic.crossedRealization` from `CriterionCrossedRealization`
to get the second condition. Write $\Delta(c_\sigma)$ for the corrected
cocycle. Injectivity of $\Delta$ yields the cocycle identity for $c$. It also
gives local constancy, since $m$ is locally constant and $v$ has an open
stabilizer. Put $y=p(v)x$. Then
$$\Delta p(c_\sigma)=y\,\sigma(y)^{-1}.$$

The finite Galois calculation adapts the local triviality argument of
`Elliptic.FirstObstructionHasse`. Choose a common finite Galois subextension
$E$ over which $y$ is defined and on whose fixing subgroup $c$ is trivial.
For this, take the compositum of a field of definition for $y$ with the
field supplied by local constancy of $c$, using $c_1=1$. The construction in
`GaloisCocycleFiniteRecovery` and `GaloisCocycle.ofValues` produces an actual
$C$-cocycle on the cover $\operatorname{Spec} E$. Its projection recovers
$p(c_\sigma)$ after refinement. The displayed identity descends to
$E\otimes_F\mathbb A_F$ by injectivity of the coefficient map. Applying each
adelic projection gives local triviality of the projected cocycle via
`Elliptic.isTrivial_baseChange_ofValues`.

Now `InnerImage.trivial_projection` gives a geometric trivialization $a$ of
the projection. Since $a\,\sigma(a)^{-1}=p(c_\sigma)$, the point
$\Delta(a)^{-1}y$ is Galois fixed. The descent lemma `exists_extend_of_fixed`
produces the required adelic point $g$.

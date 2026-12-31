# Inertial differences in the identity component

Let $i:H\to G$ be a closed immersion of affine groups over a field $K$,
with $H$ smooth. For a coefficient algebra, `fullPts` is the image of $H$ and
`neutralPts` the image of its identity component $H^\circ$. Both images are
subgroups and are preserved by coefficient maps. The lemma `awayEquations`
uses the clopen identity component and closedness of the immersion to apply
`equations` to $i(H\setminus H^\circ)$. For points already in the full image,
vanishing of these equations is equivalent to lying outside the neutral image.
Indeed the identity component inclusion is an open immersion. A field-valued
point whose location belongs to this open factors through it.

When $K$ is algebraically closed, `adjust` shows that each $d\in i(H(U))$
over a field extension $U$ admits $z\in G(K)$ with $dz^{-1}$ in the neutral
image. Lift $d$ to $H(U)$ and choose a maximal ideal containing the kernel of
its evaluation map on $K[H]$. The Nullstellensatz gives a $K$-point of $H$
there, with image $z$. Apply the equations above to the map $x\mapsto i(x)z^{-1}$.
If all these equations vanished on the original lift, they would also vanish
at the chosen specialization, where the map takes the value $1$. This would
exclude $1$ from the neutral image.

Let $V\subset U$ be a valuation ring containing $K$, and let $t:U\to U$ be
a $K$-endomorphism satisfying `Inertial`. If $b\in G(V)$, then
$b\,t(b)^{-1}$ reduces to $1$ because $t$ restricts to an endomorphism of $V$
inducing the identity on its residue field. If this difference belongs to the
full image over $U$, it belongs to the neutral image. Otherwise the equations
of the excluded components vanish over $U$, hence over $V$ and in the residue
field, again contradicting the value $1$. This is `integralNeutral`.

Finally `inertiaNeutral` uses `liftOrbit` under its closedness and finiteness
hypotheses. Suppose the stabilizer of $q$ in $G(U)$ lies in the full image,
$q^g$ is integral and $c=g\,t(g)^{-1}$ is in the full image. Choose an
integral conjugator $b$ for $q^g$. Then $d=gb^{-1}$ fixes $q$. Applying
`adjust` gives $e=dz^{-1}$ in the neutral image and $g=e b'$ with $b'=zb$
integral. The element $e^{-1}c\,t(e)=b'\,t(b')^{-1}$ still belongs to the
full image. By `integralNeutral` it lies in the neutral image. Multiplying
back by $e$ and $t(e)^{-1}$ gives the result.

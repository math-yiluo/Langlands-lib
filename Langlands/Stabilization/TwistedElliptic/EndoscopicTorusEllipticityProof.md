# Ellipticity via cocharacters of the transported toral centralizer

`endoscopicTorusEllipticity` proves `EndoscopicTorusEllipticityStatement`.
Let $T$ be the ambient torus of $Y$, and let $i:I\hookrightarrow G^*$
be the stable model at $q$. The given map $a:S\to I$ has the property that
all rational cocharacters in the toral centralizer are central in $G^*$.

Consider first a rational cocharacter $\chi$ of $G^*$ landing in the fixed
group of $T$. Since $y^{-1}\sigma(y)$ belongs to $T$, the conjugates of
$\chi$ by $y$ and by $\sigma(y)$ coincide on geometric points.
`EllipticTransport.exists_conj_descent` gives an $F$-cocharacter $\psi$
with values $y\chi(x)y^{-1}$.

The element $y^{-1}q\theta^*(y)$ lies in $T$, so it commutes with
$\chi(x)$. As $\theta^*$ fixes $\chi(x)$, we obtain
$q\theta^*(\psi(x))=\psi(x)q$. The lemma `range_le_model` upgrades this
geometric equality to containment of the range of $\psi$ in $i(I)$.
Over the algebraic closure the source is smooth, so the equality on
points gives factorization through the closed full centralizer. The
source is connected, hence the map factors through the identity component
and thus through the stable centralizer. Containment descends to $F$.

The conjugate of $i(a(S))$ by $y^{-1}$ lies in $T$ on geometric points.
Thus $\psi$ commutes with $i\circ a$ on these points. In
`centralizer_of_geom` this becomes an equality of the two product maps
on the product of the source groups, proving centralization on all tests.
The cocharacter hypothesis now makes $\psi$ central. Conjugating back and
testing on geometric points gives centrality of $\chi$.

Finally project a rational cocharacter of `Y.Usc` through the maximal
torus on the simply connected derived cover. The two compatibility
equations for the lifted twist show that the projection lands in the
fixed group of $T$. Its centrality therefore follows from the preceding
argument. The lemma `central_lift` reflects this centrality to the cover
by pulling back dynamic centralizers along the derived inclusion and the
central isogeny. The cover is semisimple, so its center is finite and
the lifted cocharacter is trivial. The inclusions into the cover are
monomorphisms, hence the original cocharacter vanishes. The criterion
`isAnisotropic_of_cocharacter_eq_zero` proves ellipticity.

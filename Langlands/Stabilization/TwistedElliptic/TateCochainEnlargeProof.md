# Proof that enlarging the splitting field changes the Tate cochain by a coboundary

`tateCochainEnlarge` proves `TateCochainEnlargeStatement`. Let
$F\subseteq E\subseteq E'\subseteq\overline F$ be finite Galois with $U$ split by
$E$. Let $x$ be a norm-zero cocharacter over $E$, and let $a,a'$ represent
$u_{E/F}$ and $u_{E'/F}$, with idele lifts $b,b'$. Put $H=\operatorname{Gal}(E/F)$,
$G=\operatorname{Gal}(E'/F)$ and $\pi\colon G\to H$ the restriction
(`AlgEquiv.restrictNormalHom E`), which is surjective.

Let $\iota$ be the idele class inclusion map and $\tau$ the extension of
cocharacters. For the corresponding norm-zero tensor cochains,
`normZeroCochain_tower` in `TateLevelChange` provides
$v\in C_{E'}\otimes X_{E'}$ with
$$(\iota\otimes\tau)\big(z_{a,x}(\pi g)\big)-z_{a',\tau x}(g)=g\cdot v-v\qquad(g\in G).$$

Apply `tensorValue` at $E'$ to this identity at $g=\sigma|_{E'}$ for
$\sigma\in\operatorname{Gal}(\overline F/F)$. By `tensorValue_tower` the
first term evaluates at $E$, and `restrictNormal_restrictNormal_tower`
gives $\pi(\sigma|_{E'})=\sigma|_E$. By `tensorValue_normZero` the
evaluated cochains are the Tate cochains $z_E,z_{E'}$ formed with the
given lifts. If $m'$ denotes the evaluation of $v$ in multiplicative
notation, `tensorValue_rho` identifies that of $g\cdot v$ with $\sigma(m')$.

This gives $z_E(\sigma|_E)/z_{E'}(\sigma|_{E'})=\sigma(m')/m'$ in `Classes U`.
With $m=m'^{-1}$ this is the asserted relation
$z_{E'}(\sigma|_{E'})=m^{-1}\,z_E(\sigma|_E)\,\sigma(m)$.

# Transporting regular cocharacters inside a reductive subgroup

The proof of `pinnedNormalizer` compares two conjugations of a Borel pair.
Write $j:H\hookrightarrow G$ for the subgroup, $T$ for the ambient centralizer
of $v$, and $z$ for the cocharacter in $H$ inducing the prescribed strictly
dominant regular cocharacter $\nu$ of the pinned torus.

First apply `WeylRestriction.align` to $v,z$ and then to $w,z$. Conjugating
by the resulting points $a,b$ of $H$ gives cocharacters with the same
parabolic in $H$ as $z$ and the pinned torus as ambient centralizer. Here
$w$ has ambient centralizer $xTx^{-1}$ by transport along the given
conjugation $x$ from $v$ to $w$.

To identify each ambient parabolic, `chamber` factors the aligned
cocharacter through its centralizer. This gives a regular cocharacter of the
pinned torus. Every fixed tangent vector belongs to the image of $H$ on the
dual numbers by hypothesis. For such a vector, membership in either ambient
parabolic can be tested on its lift in $H$ by functoriality for closed
subgroups. The parabolics there agree, so `pinnedChamber` gives equality of
the ambient parabolics.

Thus $j(a)$ and $j(b)x$ carry the same ambient Borel pair to the pair of
$z$. In `difference`, their quotient $j(a)^{-1}j(b)x$ normalizes $T$ and
preserves the Borel subgroup of $v$. The simple transitivity in
`weylBorelSimplyTransitive` makes this quotient centralize $T$. A maximal
torus is self-centralizing, so the quotient lies in $T$. This proves the
claim with $y=b^{-1}a$.

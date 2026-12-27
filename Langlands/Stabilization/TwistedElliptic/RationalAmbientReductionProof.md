# Right translation and the ambient comparison

`rationalAmbientReduction` proves `RationalAmbientReductionStatement` by
comparing one coset and its translate. The proof uses the translation laws
of `TorusResolution.Abelianization` and `SpecialBracketStatement` as hypotheses.

## Equivariance on sections

`Enlargement.Corresponds.rightTranslate` works on every test scheme of
`Corresponds`. Write $v$ for its map to the spectrum of the geometric adele
algebra and $z$ for the pullback of the adelic point $g$. Naturality of
`baseChangePointsEquiv` identifies $\psi(z)$ with the pullback of
`D.linearPart g`. Indeed, the diagonal origin in `phiAdelic` cancels the
inverse origin in `linearPart`.

For a section $y$ of the translated coset, test $yz^{-1}$ in the original
coset. Since $\psi$ preserves products and inverses, the element tested for
membership in the enlarged stable group is
$$
w\psi(y)\psi(z)^{-1}x^{-1}=w\psi(y)(x\psi(z))^{-1},
$$
where the pullbacks and inclusions are understood. The same identity gives
the reverse implication in the test. This proves equivariance without a
global representative of the original coset.

## Cancellation

Choose a connected enlargement and the equivalence $e$ supplied by the
rational comparison in `SpecialSpaceStatement`. Take $c$ to be the inverse
image of its distinguished point and let $c'$ be a right translate by $g$.
Equivariance gives `RightTranslate` from $e(c)$ to $e(c')$. If $y$ represents
the abelianization of $c$ and $z$ is an ambient value for $g$, then
$y\,\mathrm{fromAmbient}(z)$ represents the abelianization of $c'$. On the
special side, the class of $e(c')$ is the class of $e(c)$ times the ambient
image of the given inner value $z'$. Apply the assumed comparison on
transporter classes to $c'$ and $c$. Multiplicativity and left cancellation
then identify the image of $z$ with the image of $z'$ as required.

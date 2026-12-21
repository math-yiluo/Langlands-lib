# The ordinary part of an induced matrix image

For `D : TwoCosets H E` and $q:H\to\mathrm{GL}_m(\mathbb C)$ let
$J$ be the image of $H$ under `D.induce q`. The purpose of the projection
`D.firstBlock q` is to transfer reductivity of the ordinary quotient
$q(H)$ to $J$. The construction uses the upper left $m\times m$ submatrix.
On the image of $x\in H$ this submatrix is exactly $q(x)$, which proves
multiplicativity and the identity condition. The entries are coordinate
functions, so the projection is regular.

`MatrixRegular.continuous` follows from continuity of polynomial evaluation
on the entries of a matrix and its inverse. A regular homomorphism therefore
has continuous matrix entries, and its inverse entries are continuous by
composition with inversion in the source. This gives continuity into the
general linear group with the units topology. The resulting map into the
range preserves identity components, so `MatrixRegular.neutral_range` gives
connectedness of the image of a connected subgroup. Regularity also
restricts to subgroups. For algebraic connected $H$ and regular $q$ this
proves `ordinary_connected` using `induce_regular`.

In `ordinary_reductive`, assume $H$ algebraic, $q$ regular with reductive
image, and $g^{-1}(\ker q)g\subseteq\ker q$. The regular image theorem
`Algebraic.range` gives algebraicity of $J$. Let $U$ be a connected normal
algebraic unipotent subgroup of $J$. Project $U$ by `firstBlock`. Its image
is algebraic and connected by the two range lemmas. It is normal in $q(H)$
by lifting conjugation and unipotent by `ordinary_unipotent`. Reductivity
of $q(H)$ forces this image to be trivial, and `ordinary_one_iff` makes
the projection faithful on $J$, so $U$ is trivial too.

Finally `range_pair` writes the full induced image as the union of $J$
and its right translate by the image of $g$. This follows by applying the
homomorphism to the two cosets and lifting each element in the resulting
union.

# Complex matrix groups and their tori as group schemes

`MatrixSchemeStatement` asks for a connected reductive group scheme $G$ over
$\mathbb C$ and a closed representation $\rho$ with matrix image exactly $H$ on
complex points. Here `Reductive H` is the matrix condition from `SigmaData`,
and `neutral H = H` uses classical connectedness. The same $G,\rho$ must work
for every subgroup $T\le H$ supplied with a `TorusChart` $c$.

For each such $T$ there must be a closed split torus $i:S\to G$. Maximality
among charted subgroups must imply scheme maximality. Two equivalences
identify the parameter group with $S(\mathbb C)$ and the integral coordinate
lattice with $X^*(S)$. They preserve the given embedding and evaluation of
all monomial characters. In particular the image of $S(\mathbb C)$ under
$\rho i$ is exactly $T$.

For every $x\in G(\mathbb C)$, membership in `normalizerPoints i` and
`centralizerPoints i` must agree with the respective tests on the matrix
$\rho(x)$ against $T$. These are full subgroups, including all components.
The actions on points agree by the embedding identity and multiplicativity.
The evaluation formula then compares the character actions by pullback under
inverse conjugation.

This is an internal comparison of `SigmaStatement` conventions with those of
`GroupScheme.Torus.Maximal`. It separates the problem of transporting the
actual subgroups from the use of structure theorems on torus centralizers
and Weyl groups. The matrix condition on normal unipotent subgroups only
tests connected algebraic subgroups. Transporting reductivity therefore
requires controlling the image of the unipotent radical with those properties.

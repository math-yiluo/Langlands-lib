# Character restriction and rational lifting in a central extension

`CentralRationalIndicesStatement` concerns a central exact sequence
$1\to K\xrightarrow{k}B\xrightarrow{\pi}H\to 1$ of connected reductive groups over a number
field $F$, with $K$ commutative. Write $X_F$ for the group of rational characters and
$\mathbb A$ for the adeles of $F$. Both indices

$$
[X_F(K):k^*X_F(B)]\quad\text{and}\quad
[H(F)\cap \pi B(\mathbb A):\pi B(F)]
$$

are finite. The second index equals the number of classes in $\Sha^1(F,K)$ whose
image in $H^1(F,B)$ is neutral. Here `ShaOne` uses triviality after diagonal extension
to geometric adeles, as in `ConnectedTamagawa`.

This intermediate statement comes from the factors `characterIndex` and `liftingIndex`
in `CentralTamagawaIndex`. The character index measures restriction to the central
kernel. For the lifting index the connecting map assigns to a rational point the
cocycle of a geometric lift. Its class is locally trivial precisely for the points
in the intersection above. This description uses the neutral fibre of a map of
pointed sets, so it requires no group structure on $H^1(F,B)$.

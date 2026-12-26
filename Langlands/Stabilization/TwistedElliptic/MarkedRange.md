# Integral characters of a marked elliptic pair

Write $G^*$ for the group of the quasi-split chart, $t:T\to G^*$ for the
marked maximal torus, $q:T\to T_\theta$ for the coinvariant map and
$i:T_\theta\to H$ for the endoscopic marking. Write $b$ for base change to
$\bar F$ and $d:G_{\bar F}\to G^*_{\bar F}$ for the inner isomorphism.
Here $X_F$ denotes the group of rational characters.

## Statement and use

`MarkedRangeStatement` asserts that for every connected reductive $G$ over
a number field, every twisted inner form and every `EllipticEndoscopy` of
its chart, the following two integral subgroups of $X_{\bar F}(T)$ agree
$$
 b q^*i^*X_F(H) = (bt)^*(d^{-1})^* b\bigl(X_F(G)^\theta\bigr).
$$

This is a derived comparison for the split conorm in Labesse (2004), IV.3,
pp. 516–519 and V.4, pp. 528–529, and the character indices in
Kottwitz–Shelstad (1999), §6.4, pp. 99–101. In `MarkedCharacters`, the
identification of character groups with matching adelic logarithms uses
precisely this equality. A comparison of ranks alone would lose the
integral indices needed for the split Haar measures.

## Reduction proved here

`torus` maps $X_F(T)^{\theta_T}$ into the geometric character group by
base change. The proof of `norm_range` identifies this invariant group
with $q^*X_F(T_\theta)$ before base change. One direction uses
`EndoscopicTorus.twistT_comp_norm`. For the converse, evaluate an invariant
character on $x\theta_T(x)^{-1}$ over every test scheme. It takes the value
one. Since the first quotient $T\to V=T/T^{\theta_T}$ is an epimorphism of
schemes, restriction to the map $V\to T$ vanishes. This is the full scheme
kernel of $q$. The quotient map $q$ is fpqc, since it is fppf and affine.
`FpqcHomDescent` therefore descends the character itself. Consequently
`endoscopic_le` gives containment in the image of `torus`, and
`endoscopic_eq_iff` proves that equality is equivalent to surjectivity of
$i^*$, using injectivity of base change and of pullback along $q$.

`transferred_twist` proves that $(d^{-1})^* b$ intertwines the twists.
The inner automorphism in the compatibility of the twisted charts acts
trivially on every character. Injectivity then detects twist invariance
on either side of a character correspondence. The same detection holds
for $t^*$ since $t$ intertwines the twists and its range contains the
centre, which detects rational characters.

`comparison` deduces the displayed equality under three hypotheses.

* `InnerDescent` says the transferred rational characters are exactly
  $bX_F(G^*)$ before taking twist invariants.
* `Extension` says every invariant rational character of $T$ extends to
  $G^*$. The preceding injectivity forces the extension to be invariant.
* Every rational character of $T_\theta$ extends to $H$.

Under the first two hypotheses `ambient_eq` identifies the right hand
side with the image of `torus`. The third identifies the left hand side
with that same image. The unconditional statement leaves all three
points to be justified and includes none of them as assumptions.

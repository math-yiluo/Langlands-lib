# From finite Galois bounds to continuous cohomology

Fix a commutative group scheme $U$ over a number field $F$ and put
$C=$ `Adelic.Classes U`. Assume the underlying scheme is affine and the
structure map is locally of finite type. Write $\Gamma=\operatorname{Gal}(\bar F/F)$
and $G_L=\operatorname{Gal}(L/F)$ for a finite Galois subextension $L$.

A `ClassBounds.Model U L` consists of a representation $V$ of $G_L$ over
the lifted integers with an additive embedding $\Phi:V\to C$ that is
equivariant along restriction and whose image contains the level-$L$ classes
of `ClassLevels`. The results `finite_one` and `finite_two` transfer a
uniform finite bound at all sufficiently large levels to finiteness of
$H^1(\Gamma,C)$ and $H^2(\Gamma,C)[n]$, respectively. The argument extends
the finite-level cocycle method of `ClassVanishing` and `TateBijective` to
finite families and torsion relations.

## Lifting cochains

A locally constant cochain of one or two variables has finite image by
compactness. `exists_levelClass_finset` puts all its values at one level,
and `levelClass_inclusion` keeps them there after enlargement. The finite
Galois right-invariance lemmas for one and two variables give a level above
which the cochain factors through restriction in each variable. Choosing a
section of restriction thus gives a cochain on $G_L$. Each value lifts to
$V$ by the defining property of $\Phi$. Injectivity and equivariance of
$\Phi$ and surjectivity of restriction imply the cocycle equations in $V$.

If a 2-cocycle $a$ represents a class killed by $n$, choose a locally
constant 1-cochain $b$ with $a^n=\partial b$. `lift_two` lifts both
cochains at the same level. The identity becomes $nw=\partial v$ for their
additive lifts $w,v$. This step ensures that the lifted class lies in the
subgroup on which the finite-level bound holds.

## Comparing classes

`compare_one` and `compare_two` use the explicit criteria `H1π_eq_iff` and
`H2π_eq_iff` for equality of finite-group classes. A coboundary witness
maps back via $\Phi$ and restriction to a witness for the original classes.
In degree two, the resulting 1-cochain is locally constant since it is
invariant under right translation by the subgroup fixing $L$.

If the continuous group in question were infinite, choose $B+1$ distinct
classes for a uniform finite bound $B$. Choose representatives, and in
degree two choose the witnesses above as well. The filter `atTop` on the
finite Galois subextensions permits a common level for this finite family
and the bound. Equality of any two lifted classes would give equality of
the original ones. This would embed $B+1$ elements in a group of size at
most $B$, a contradiction. Only the comparison of individual witnesses
is needed, so the models at different levels require no transition maps.

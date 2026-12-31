# Counting the minimal Levi classes in twisted rank one

Fix a regular twisted rational point and a model of its centralizer. Write
$E$ for `centralizerParameter` and choose a section of the torus logarithm.
The following count is an internal consequence of the flag translation
and opposite pair theorems.

In any rank, a Levi wall specifies a type, a rational twisted Levi class
above the point's twisted conjugacy class, and an orbit outside that type.
Its linear part maps $E$ onto $\mathbb R$. Indeed, take the corresponding
incident flag and prescribe the same real value at every orbit outside
the type using `flagLinear_surjective`. In particular, one wall forces
$E$ to be nontrivial. Conversely, in the absence of walls every vector
satisfies all homogeneous inequalities, since any index for one of them
would give a wall by the flag to Levi class bijection. The homogeneous
region is the singleton zero by `parameterRegion_zero`.

Suppose the based permutation on the simple relative roots has exactly
one orbit. A rational minimal Levi class then gives a wall. If $E$ is
nontrivial, `nonempty_rankOnePair` gives an oriented opposite pair of
minimal walls. Any other minimal class would give a zero linear form by
the vanishing property of the pair, contradicting surjectivity. Thus the
pair exhausts the minimal classes. `RankOnePair.classEquiv` sends the
right class to `true` and the left class to `false`, and the coordinate
of the pair identifies $E$ with the real line. For trivial $E$ there are
no minimal classes. Together these cases give `card_minimalClass`,
$$
\#\,\text{regularLeviClasses}(b,\varnothing,s)=2\dim_{\mathbb R} E.
$$

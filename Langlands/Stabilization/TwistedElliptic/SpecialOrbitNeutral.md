# Descending the comparison of neutral centralizers

`SpecialOrbit.projected_neutral` is a geometric lemma for the local signs
in [SpecialOrbitalReduction](SpecialOrbitalReduction.md). It follows from
the enlargement and transporter equations of J.-P. Labesse, *Stable twisted
trace formula: elliptic terms* (2004), §IV.2, pp. 513–514. The descent
argument below supplies the field of definition needed for comparing ranks
and real Killing forms.

Let $Y$ be the enlarged inner form. Suppose $x$ transports $\epsilon$ and
$x\,Y(g)$ transports $\delta$ to the same special point, with $g$ an
adelic point of $Y.B$ and $Y(g)$ its image under the inner isomorphism.
For any projection $\varphi:\mathbb A_F\to K$ into a characteristic-zero
field, the two projected neutral centralizers are isomorphic over $K$.
Quasi-semisimplicity of the projection of $\epsilon$ implies that of
$\delta$.

## A common conjugator

`embedding` descends the original closed subgroup to an inclusion
$j:G\to Y.B$. Indeed the composite of the original inner isomorphism,
the quasi-split inclusion and the inverse enlarged inner isomorphism is
Galois equivariant. The two inner descent formulas use the same cochain
under the inclusion. Closedness can be checked over the algebraic closure.

At a geometric point over the geometric adeles, `at_geometric` lifts the
point to the cover in the enlargement factorization. This writes $Y(g)$
as a central factor times the image of a chart point corresponding to
$y$ in $G$. Equating the transporter formulas, then cancelling the central
factor fixed by the extended twist, gives
\[
 \delta=y^{-1}\epsilon\theta(y).
\]
Here all points have been pulled back to the geometric test scheme.
The cancellation uses injectivity of the quasi-split inclusion and
`CosetChart.of_chart_conj` from [SpecialEndpointLogProof](SpecialEndpointLogProof.md).
For ordinary conjugation the same central factor cancels. Compatibility
of the inclusion square on test points (`TestIso.ofClosure_square`)
therefore gives, for every $a$,
\[
  g j(a) g^{-1}=j(yay^{-1}).
\]

`lift_projection` combines an embedding $\bar F\to\bar K$ with the
composite $\mathbb A_F\to K\to\bar K$ on the tensor factors. Its
restriction to the adeles is the original projection followed by extension
to $\bar K$. `projected_point` and the base change equivalence for points
then turn both equations into equations over $\bar K$ for the base changed
groups.

## Descent over the coefficient field

`descend_conj` turns the second equation into equality of morphisms by
geometric point extensionality. Conjugation by $g$ is defined over $K$.
The closed subgroup conjugacy descent theorem therefore gives an
automorphism of $G_K$ inducing conjugation by $y$ after base change.
In `neutral_of_conj` the first equation transfers quasi-semisimplicity
and shows that this automorphism intertwines the two twisted adjoint
maps. Transporting the representing object of the fixed subgroup functor
and taking identity components gives the required isomorphism over $K$.

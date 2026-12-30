# Transport through a quotient by a fixed subgroup

In the comparison of elliptic indices, one needs to pass from the ambient
tori to quotients by their fixed subgroups. `FixedProjection w q` records
that $q$ is an fppf quotient of tori by the full fixed subgroup of $w$.
This condition is stable under extension to the algebraic closure by base
change of the kernel and fixed subgroup. The quotient is surjective on
geometric points by surjectivity and local finite presentation.

The lemma `factor` descends a morphism intertwining two endomorphisms.
Indeed, on all test schemes it maps fixed points to fixed points. Thus its
composite with the second quotient kills the kernel of the first quotient,
and `TorusQuotient.descend` applies. Descending a map and its inverse gives
`factor_iso` by cancellation of the quotient maps.

The geometric versions `iso` and `family` take the intertwining identity
on geometric points. Extensionality for torus maps upgrades that identity
to one of morphisms. For a locally constant family, uniqueness of descent
shows that the descended family is constant on every neighbourhood where
the original one is constant.

For a map $f$ intertwining $w$ and $u$, `bounded` transfers a bound $n>0$
on the exponent of the geometric kernel of $f$ to the kernel of its
descended map. Lift a point in the latter kernel to $x$. Then $f(x)$ is
fixed, so $w(x)/x$ lies in the kernel of $f$. Hence $x^n$ is fixed by $w$,
which proves the assertion. This argument is used for the differential
between the projected tori in the comparison of Labesse IV.1.3.

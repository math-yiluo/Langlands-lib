# Local sharp projections and transfer

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
X.6.1(i), pp. 1220–1221 and X.6.2(i), pp. 1222–1223, concern
the conjugation action of \(G_\sharp(F)\) in a rational twisted chart.
`Sharp.LocalAction` takes a finite abelian presentation of
\(Q=G_\sharp(F)/\operatorname{im} G(F)\) and the pullback action on
the quotient of tests by the joint kernel of the orbital integrals.
For lifts \(s:Q\to G_\sharp(F)\), `project` is
\[
 f^\xi=|Q|^{-1}\sum_{q\in Q}\xi(s(q))\,s(q)f .
\]
Here \(a f\) evaluates \(f\) at \(a^{-1}\gamma a\).
`Extension` allows all characters restricting to the given \(\omega\),
as used in X.6.3. For \(\omega=1\) these are precisely the characters
of the quotient appearing in X.6.1.

`Sharp.LocalTransfer` uses `Endoscopy.SimultaneousTransfer.Diagram`
in fixed Haar coordinates. The endoscopic inputs are an injective
simultaneous transfer to the elliptic data, determination of stable
classes by the indicated regular rows, and normalized matching on those
rows. Each datum has a character `omegaSharp` with the transfer factor
law of I.2.7, p. 42. In particular its value at \(a\) multiplies the
factor when the source point is replaced by \(a^{-1}\gamma a\).
`transport` specifies how conjugation permutes the finite support of
each row, including the rational change of representative \(g\) and
its weight \(\omega(g)\) in the orbital integral. The construction
of the endoscopic data, factors and characters and these local transfer
properties are hypotheses.

`SharpProjectionStatement` asserts that transfer of \(a f\) at \(e\)
multiplies the transfer of \(f\) by \(\omega_\sharp^e(a)^{-1}\).
Projection keeps the transfer exactly when \(\omega_\sharp^e=\xi\)
and gives zero otherwise. The projections are independent of the lifts,
transform by \(\xi^{-1}\), and sum to \(f\) over the distinct characters
of the data. A nonzero projection requires some such datum with nonzero
transfer of \(f\).

For the unit, choose the chart origin in \(\tilde K\) so the indicator
is that of \(K\). A nonzero projection forces \(\xi\) to be trivial
on \(K_\sharp\) containing the image of \(K\). This assertion takes
either preservation of \(\tilde K\) under \(K_\sharp\), or the two
inputs from VII.2.1(ii) and (3), pp. 775–776, used in X.6.2.
In the latter case the unit transfers to zero off the unramified data
and the characters of unramified data are trivial on \(K_\sharp\).
The unramified condition uses the distinguished inertia lifts \((1,i)\)
in pinned coordinates.

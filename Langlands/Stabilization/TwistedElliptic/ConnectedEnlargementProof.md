# A connected enlargement with the prescribed quotient

The argument follows Labesse, *Stable twisted trace formula: elliptic terms*,
IV.2, pp. 512–514. Write \(G\) for the group of the quasi-split chart and
\(Z_L\) for the part of its centre fixed by the twist. The point \(q\) is
geometric. Specialness is imposed using the given twisted inner form.

The proof applies `connectedEnlargementReduction`. For a quasi-semisimple
point, `stableIdentityReductive` gives reductivity of the identity component
of the stable centralizer. It transports the result of `neutralReductive`
along the isomorphism of identity components of the stable and full twisted
centralizers. Take a maximal torus in the simply connected cover of the
derived group of this component. By `stableToralCentralizer`, the centralizer
of its image in the stable centralizer is closed and representable. Its
centralizer in \(G\) is a maximal torus preserved by the twisted adjoint
action of the point.

## Descent and the resolution

A special point is semi-special, so `semiSpecialDescent` gives a closed
model over the number field \(F\) of the geometric stable centralizer.
This proves the first assertion. Fix **any** such model \(I\). The preserved
Borel pair lets us apply the two geometric assertions over \(\bar F\).
`StableModelResolution` compares the geometric identity components,
descends reductivity of \(I^\circ\), and constructs the centralizers over
\(F\) whose base changes give the required inclusions and maximal torus.

For the square in Labesse IV.1, `derivedCoverLift` lifts the inclusion
\(I^\circ\to G\) to the simply connected covers of the derived groups.
`derivedCoverMaximalTorusComap` gives the maximal torus above the ambient
torus. `torusClosedQuotient` supplies the quotient in the last term of
the resolution.

## The given quotient survives enlargement

Now fix **any** resolution with quotient \(v:T\to V\). Embed \(Z_L\) in a
torus \(Z\). The construction in `CentralEnlargement` forms
\[
H=(G\times Z)/Z_L
\]
using the antidiagonal embedding, and extends the twist by the identity on
\(Z\). Let \(j:G\to H\) be the natural inclusion. Take \(I_H\) and \(T_H\)
to be the schematic images of \(I^\circ\times Z\) and \(T\times Z\).
In particular \(I_H\) is connected. By `stableModelGeneration` the closed
subgroup \(j^{-1}(I_H)\) contains \(I\), since it contains \(I^\circ\)
and \(Z_L\). Conversely the overlap with \(G\) contributed by \(Z\)
lies in \(Z_L\subset I\), giving equality.

The map \(v\) on the first factor of \(T\times Z\) descends to an fppf
quotient \(v_H:T_H\to V\) with kernel \(T_H\cap I_H\). This intersection
is a torus, obtained from \(Z\) and a maximal torus of \(I^\circ\)
contained in \(T\). The composite of \(T\to T_H\) with \(v_H\) equals
the original \(v\). Thus the construction retains both \(V\) and the
specified map to it.

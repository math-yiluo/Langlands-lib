# A three-term complex of tori for the stable centralizer quotient

Labesse, *Stable twisted trace formula*, IV.1, pp. 509–510, represents the
abelianization of \(I\backslash G\) by a square of diagonalizable groups.
`TorusResolutionStatement` states the existence of the ingredients of a
torus model of that square. It applies over a field of characteristic zero
to the stable centralizer of a rational quasi-semisimple point \(p\theta\)
of a twisted space under a connected reductive group \(G\).

## The square

`TorusResolution i` uses a closed inclusion \(i:I\to G\). The simply
connected covers are covers of the derived groups of \(I^\circ\) and \(G\).
The lift \(I_{\rm sc}\to G_{\rm sc}\) commutes with the maps to \(G\).
For a maximal torus \(S_{\rm sc}\) in \(I_{\rm sc}\), `toralCentralizer`
forms \(S=Z_I(S_{\rm sc})\) inside \(G\) by intersecting \(I\) with
the centralizer of the image of \(S_{\rm sc}\). The centralizer condition
is tested after all further changes of test scheme.

The resolution requires \(S\subseteq T=Z_G(S)\) with \(T\) a maximal torus.
The maximal torus \(T_{\rm sc}\) is the inverse image of \(T\) in
\(G_{\rm sc}\). The maps \(f:S_{\rm sc}\to T_{\rm sc}\) and
\(r:T_{\rm sc}\to T\) are compatible with the lift and covering maps.
The existence assertion also requires that \(T\) can be chosen stable under
\(\operatorname{Ad}(p\theta)\).

## Passing to tori

The quotient \(v:T\to V=T/S\) is an fppf cover onto a torus with kernel
the indicated subgroup functor. `GeometricExact` states surjectivity and
the kernel description on points over every algebraically closed extension.
The statement includes this assertion for every resolution of the stable
centralizer inclusion.

To see the origin of `TorusResolution.tori`, write the total complex of
the square in multiplicative notation as
\[
 S_{\rm sc}\xrightarrow{x\mapsto(rf(x),f(x))}
 S\times T_{\rm sc}\xrightarrow{(s,t)\mapsto r(t)s^{-1}}T .
\]
Projection onto \(T_{\rm sc}\) in the middle and \(v\) on the right give
the complex `ThreeTori` in degrees \(-2,-1,0\)
\[
 S_{\rm sc}\xrightarrow{f}T_{\rm sc}\xrightarrow{v r}V .
\]
On geometric points the exactness condition makes the projection
surjective in each degree with kernel \(S\xrightarrow{\mathrm{inv}}S\)
in degrees \(-1,0\). This explains why the latter model removes a possibly
disconnected group before taking adelic points, a concern in IV.2, p. 513.
No surjectivity on arbitrary rings of points is required. The file states
the existence and geometric exactness assertions without proving them.

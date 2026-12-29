# Complementary endomorphisms and the algebraic fundamental group

For a group scheme \(P\) over a scheme \(S\), `Complementary f g` means
that \(f(x)g(x)=x\) on the points of every scheme over \(S\). The
projections of a direct product followed by the inclusions of the
respective factors motivate this condition.

For a connected reductive group over a field, the two induced maps on
the algebraic fundamental group with respect to a separable closure
then satisfy

\[
  \pi_1(f)+\pi_1(g)=\mathrm{id}_{\pi_1(P)}.
\]

The proof of `Complementary.fundamental_add` proceeds through a single
maximal torus. First, the condition survives base change by the point
equivalence for pullbacks. Computing \(yx\) both as \(f(yx)g(yx)\) and as
\(f(y)g(y)f(x)g(x)\) and cancelling gives \(f(x)g(y)=g(y)f(x)\).
Consequently, if \(x\) and \(y\) commute, then \(f(x)\) commutes with
\(y=f(y)g(y)\). The same holds for \(g(x)\).

For a self-centralizing closed torus \(T\hookrightarrow P\), this calculation
places the images of \(T\) under both maps in its centralizer on every
test scheme. Because the centralizer equals \(T\), both restrictions
factor through \(T\). Cancelling its inclusion shows that the sum of the
two endomorphisms of the commutative group scheme \(T\) is its identity.

Apply this argument to the chosen maximal torus after base change,
using the maximal torus centralizer theorem and compatibility of the
centralizer with pullback. Represent each element of \(\pi_1(P)\) by a
cocharacter of the torus. The characterization of the induced maps on
the quotient by the coroot image uses these two restrictions and the
identity comparison of the chosen presentation with itself. Additivity
of composition on the torus gives the required identity on the quotient.

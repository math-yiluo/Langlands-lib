# A self-intertwining basis from the Weyl operators

`RGroup.WeylBasisStatement` combines the scalar quotient and splitting
cover of Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993),
§2, pp. 85–87, with a dimension criterion for independence. It applies
before Hilbert completion.

Fix a nonzero complex representation \((V,\rho)\) of \(G\) with invariant
positive form \(b\). On the normed carrier given by \(b\), let \(U\) be
a `WeylAction` of a finite group \(W\). Thus \(U(1)=1\), the \(U(w)\)
preserve norms and their product law holds up to nonzero scalars.
Assume that these operators commute with \(\rho\) and span all algebraic
\(G\)-endomorphisms of \(V\). For the quotient \(\mathcal R\) by the
subgroup acting by scalars, assume also
\[
 |\mathcal R| \leq
 \dim_{\mathbb C}\operatorname{span}\{U(w):w\in W\}.
\]
These assumptions isolate the commuting algebra and dimension assertions
needed from the representation theory of the inducing data.

There exists a normalized section of the quotient. For each such section
\(t\), the family \(A(r)=U(t(r))\) is linearly independent. It has a
multiplier \(\eta\) with \(A(rs)=\eta(r,s)A(r)A(s)\) admitting a finite
splitting cover. For every finite splitting cover \(p:E\to\mathcal R\)
with splitting function \(\xi\) for this multiplier, the operators
\[
 R(e)=\xi(e)^{-1} A(p(e))
\]
form a representation satisfying `SmoothBasis` with central subgroup
\(\ker p\) and character \(\chi=\xi|_{\ker p}\). In particular the
operators over the kernel act by \(\chi^{-1}\), and the identity lies
outside the span of the operators over the other cosets.

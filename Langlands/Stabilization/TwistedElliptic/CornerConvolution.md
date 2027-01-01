# Convolution with a fixed factor away from one place

`Langlands.Analysis.exists_corner_convolution` gives the operator identities
needed to vary one local component of an adelic test. Let \(G,L\) be
second countable topological groups with Borel structures and s-finite
Haar measures \(\mu,\nu\), respectively. Assume right invariance of
\(\mu\) and inversion invariance of \(\nu\). Let \(\pi\) be an isometric
action of \(G\) by bounded complex linear maps on a Hilbert space, with
strongly measurable orbits. Take continuous homomorphisms
\(j:L\to G,\ p:G\to L\) with \(p j=\mathrm{id}\).

Fix a compact open subgroup of \(L\). For each element \(b\) of its
Hecke corner put \(f_b(g)=w(g)b(p(g))\), where \(w\) is continuous and
invariant on both sides under \(j(L)\). Suppose each \(f_b\) has compact
support. The proof uses integrated actions on vectors to define
\[
 R(b)x=\int_L b(l)\pi(j(l))x\,d\nu(l), \qquad
 T(b)x=\int_G f_b(g)\pi(g)x\,d\mu(g).
\]
The integrated action norm bound, adjoint formula and convolution
theorem give \(\|R(b)\|\leq\int |b|\,d\nu\), \(R(b^*)=R(b)^*\) and
\(R(b*c)=R(b)R(c)\). No assertion about sending the corner unit to the
identity operator is needed.

The other products follow from the two expressions
\[
 f_{b*c}(g)
 =\int_L c(l) f_b(gj(l)^{-1})\,d\nu(l)
 =\int_L b(l) f_c(j(l)^{-1}g)\,d\nu(l).
\]
For the first expression use inversion and a left translation in \(L\)
to recover the convolution integral at \(p(g)\). For the second use the
definition of convolution directly. The right and left invariances of
\(w\) remove the respective translations of that factor.

The private lemma `exchange_shift` applies Fubini after multiplication by
\(\pi(g)x\). In each case the translation in \(G\) preserves measure,
so the integral of the norm of the translated weight in \(g\) is constant
in \(l\). The remaining factors in the estimate are the absolute value
of the local weight and \(\|x\|\). After exchanging the integrals,
translate \(g\) on the appropriate side and use the homomorphism law for
\(\pi\). Commuting bounded linear maps with integration gives
\(T(b*c)=T(b)R(c)=R(b)T(c)\).

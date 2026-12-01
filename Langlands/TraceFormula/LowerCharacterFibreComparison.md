# Comparing two trace sums on the character fibre of a lower index

[`BoundedCharacterTraceComparison`](BoundedCharacterTraceComparison.md)
compares two character expansions on the fibre of an index of the first
family. This module states and proves the comparison on the fibre of an
index of the second family, first for bounded characters of arbitrary
local algebras, then for products of characters of finite families of
algebras, and finally for the spherical trace expansions of the cyclic
base change comparison.

## Statements

`BoundedCharacterLowerFibreComparisonStatement` takes coefficient families
\(a_i\) (\(i\in I\)) and \(b_j\) (\(j\in J\)), a family of complex
\(\mathbb C\)-algebras \(H_x\) indexed by places \(x\in W\), and algebra
characters \(\chi_z(x)\colon H_x\to\mathbb C\) for \(z\in I\sqcup J\). It
assumes

* for each place and each element \(h\in H_x\), a bound on
  \(\lVert\chi_z(x)(h)\rVert\) uniform in \(z\);
* for each place and each \(h\), an element \(h'\) with
  \(\chi_z(x)(h')=\overline{\chi_z(x)(h)}\) for all \(z\);
* for each finite set \(T\) of places and each family of elements
  \(h_x\), the series \(\sum_i a_i\prod_{x\in T}\chi_{i}(x)(h_x)\) and
  \(\sum_j b_j\prod_{x\in T}\chi_{j}(x)(h_x)\) have sums \(A\) and \(B\)
  with \(A=cB\).

The conclusion is that for every \(j_0\in J\),

$$
\sum_{i:\ \chi_i=\chi_{j_0}} a_i \;=\; c\sum_{j:\ \chi_j=\chi_{j_0}} b_j ,
$$

where \(\chi_z=\chi_{j_0}\) means equality of the characters at every place,
and the sums are `tsum` over the subtypes.

`ProductCharacterLowerFibreComparisonStatement` is the version for pure
arrays of Hecke tests. Each place \(p\in V\) carries a finite family
\(Q_p\) of \(\mathbb C\)-algebras \(U_{p,q}\), and each index
\(z\in I\sqcup J\) carries characters \(\nu_z(p,q)\) of \(U_{p,q}\). The
coefficients \(\mathrm{upper}_i(x)\) and \(\mathrm{lower}_j(x)\) depend
on an additional parameter \(x\in X\), which is held fixed in the
comparison. The hypotheses are the uniform bound and the simultaneous
conjugation for each \(U_{p,q}\), and, for every \(x\), every finite set
\(S\) of places and every array \(h_{p,q}\in U_{p,q}\), convergence of

$$
\sum_i \mathrm{upper}_i(x)\prod_{p\in S}\prod_{q}\nu_i(p,q)(h_{p,q})
\quad\text{and}\quad
\sum_j \mathrm{lower}_j(x)\prod_{p\in S}\prod_{q}\nu_j(p,q)(h_{p,q})
$$

to sums \(A\) and \(B\) with \(A=cB\). The conclusion is the same equality
of fibre sums for every \(x\) and every \(j_0\in J\), with the fibre of
\(j_0\) consisting of the indices \(z\) with \(\nu_z(p,q)=\nu_{j_0}(p,q)\)
for all \(p\) and \(q\).

`SphericalLowerFibreComparisonStatement` is the case of spherical Hecke
algebras in cyclic base change, in the form in which the spherical trace
expansions are stated in `HasCuspidalSphericalTraceComparison`
([`CuspidalSphericalTraceAssembly`](CuspidalSphericalTraceAssembly.md)).
Let \(E/F\) be number fields, \(B\) a finite set of finite places of
\(F\), and \(V\) the finite places of \(F\) outside \(B\). For \(p\in V\)
and each place \(q\) of \(E\) above \(p\), `b p q` is a homomorphism from
the spherical Hecke algebra of \(\mathrm{GL}_{r+1}(E_q)\) to that of
\(\mathrm{GL}_{r+1}(F_p)\) that is an unramified base change homomorphism
of degree the residue degree of \(q\) (`IsUnramifiedBaseChangeHom`). Upper
indices \(i\in I\) carry characters \(\chi^U_i(p,q)\) of the upper
spherical Hecke algebras, lower indices \(j\in J\) characters
\(\chi^F_j(p)\) of the lower ones. The hypotheses are:

* \(\lVert\chi^U_i(p,q)(h)\rVert\) and \(\lVert\chi^F_j(p)(h)\rVert\) are
  bounded by the integral of \(\lVert h\rVert\) against `sphericalHaar`;
* all characters take complex conjugate values at the adjoint `star h`;
* for every \(x\), every finite \(S\subseteq V\) and every array
  \(h_{p,q}\) of upper spherical functions, the series
  \(\sum_i \mathrm{upper}_i(x)\prod_{p\in S}\prod_q\chi^U_i(p,q)(h_{p,q})\)
  and
  \(\sum_j \mathrm{lower}_j(x)\prod_{p\in S}\prod_q\chi^F_j(p)(b_{p,q}(h_{p,q}))\)
  have sums \(A\) and \(B'\) with \(A=cB'\).

The conclusion: for every \(x\) and every \(j_0\in J\), the sum of
\(\mathrm{upper}_i(x)\) over the \(i\) with
\(\chi^U_i(p,q)=\chi^F_{j_0}(p)\circ b_{p,q}\) for all \(p,q\) equals
\(c\) times the sum of \(\mathrm{lower}_j(x)\) over the \(j\) with
\(\chi^F_j(p)\circ b_{p,q}=\chi^F_{j_0}(p)\circ b_{p,q}\) for all
\(p,q\). The lower fibre is defined by the base-changed characters, which
can be coarser than equality of the characters \(\chi^F_j\) themselves.

## Proofs

`boundedCharacterLowerFibreComparison` follows the proof of
`boundedCharacterTraceComparison` with the fibre taken at `.inr j₀`. The
empty product gives summability of both coefficient families. On
\(I\sqcup J\) put the coefficients \(a_i\) on the first side and
\(-c\,b_j\) on the second; for every finite product of tests their
weighted sum is \(A-cB=0\). `boundedCharacterSeparation`
([`BoundedCharacterSeparationProof`](BoundedCharacterSeparationProof.md))
then gives a zero sum on the fibre of `.inr j₀`. The fibre indicator
restricts on each side to the indicator of the fibre in \(I\) or in
\(J\), and splitting the sum over the disjoint union with
`Summable.tsum_sum` gives the equality.

`productCharacterLowerFibreComparison` reduces to the first statement.
At each place the arrays \(h=(h_q)_q\) form a monoid under coordinatewise
multiplication, and `productSphericalCharacter` (defined with
`productSphericalCharacter_injective` in `PureHeckeTraceWeights`) turns the family
\(\nu_z(p,\cdot)\) into the multiplicative character
\(h\mapsto\prod_q\nu_z(p,q)(h_q)\). The bound for the product is the
product of the bounds (by `Finset.prod_le_prod₀`), and the array of
conjugating elements conjugates the product. `pureHeckeCharacterExtension`
([`PureHeckeTraceWeights`](PureHeckeTraceWeights.md)) extends these
characters to algebra characters of the monoid algebras that are still
bounded and admit simultaneous conjugation, and `pureHeckeTraceWeights`
extends the hypothesis from pure arrays to all elements of the monoid
algebras. `boundedCharacterLowerFibreComparison` applies to the extended
characters. Two extended characters agree exactly when the multiplicative
characters agree (the injectivity part of `pureHeckeCharacterExtension`),
and these agree exactly when all coordinate characters agree
(`productSphericalCharacter_injective`), so the fibres are the stated
ones.

`sphericalLowerFibreComparison` applies the product version with the
upper spherical Hecke algebras at every place and, on \(I\sqcup J\), the
characters \(\chi^U_i(p,q)\) on the first side and
\(\chi^F_j(p)\circ b_{p,q}\) on the second. At an element \(h\) the sum of
the \(L^1\) norms of \(h\) and of \(b_{p,q}(h)\) bounds both families. The
adjoint `star h` conjugates the upper characters by hypothesis and the
lower ones because \(b_{p,q}\) commutes with the adjoint
(`unramifiedBaseChangeAdjoint`). The same character data, with the fibre
of an upper index, is used in
`HasCuspidalSphericalTraceComparison.to_heckeComparison`.

## Origin

In the comparison of trace formulas for cyclic base change one varies
the spherical Hecke functions at the unramified places outside a finite
set and keeps the terms with prescribed Hecke eigenvalues: Arthur and
Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1, §6.3, identities (6.2)–(6.3), printed
pp. 54–56; Henniart and Lemaire, *Changement de base et induction
automorphe pour GL(n) en caractéristique non nulle* (2011), II.6.6 and
II.6.10. For the descent direction the prescribed eigenvalues
are those of a summand of the twisted (upper) side, which is the fibre of
`BoundedCharacterTraceComparison`. For the lift direction the prescribed
eigenvalues are determined by a summand of the ordinary (lower) side:
one keeps the twisted summands whose Hecke characters equal the given
lower summand's characters composed with the base change homomorphisms
of Hecke algebras. This module provides that fibre. The
statements and their reductions to bounded character separation are
derived for this use and do not appear in the sources.

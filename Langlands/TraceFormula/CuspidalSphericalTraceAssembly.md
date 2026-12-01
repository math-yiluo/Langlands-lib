# Cuspidal trace comparison from spherical arrays

## The hypothesis `HasCuspidalSphericalTraceComparison`

The setting is an extension \(E/F\) of number fields in a common universe,
both with compact adele quotient, a rank \(r\), a finite place \(v\) of
\(F\), a cuspidal operator realization `T` of \(\mathrm{GL}_{r+1}\) over
\(E\) with a spectral presentation `P`, a Haar measure `μ` on
\(\mathrm{GL}_{r+1}(F_v)\), a family `f` of Schwartz–Bruhat tests on that
group indexed by a type `X`, and a complex function `twisted` on `X`.

`HasCuspidalSphericalTraceComparison v T P μ f twisted` is a conditional
package of data. It asserts the existence of index types `I` (upper) and
`J` (ordinary), a finite set `B` of finite places of \(F\), and for every
place \(p\notin B\) the following.

* For every place \(q\) of \(E\) above \(p\), an algebra homomorphism `b p q`
  from the spherical Hecke algebra at \(q\) to the one at \(p\). The place
  \(q\) has ramification index one, and `b p q` is an unramified base change
  homomorphism of degree the residue degree of \(q\).
* Characters `χU i p q` of the upper spherical algebras for \(i\in I\) and
  `χF j p` of the lower spherical algebras for \(j\in J\). Each is bounded
  by the \(L^1\) norm for the spherical Haar measure and sends the adjoint
  of a function to the complex conjugate of its value.

There are coefficient functions `upper : I → X → ℂ` and
`lower : J → X → ℂ` and one scalar \(c\). For every \(x\in X\), every
finite set \(S\) of places outside `B` and every array \(h\) of upper
spherical functions, the series
\[\sum_i \mathrm{upper}_i(x)\prod_{p\in S}\prod_{q\mid p}\chi U_{i,p,q}(h_{p,q}),
\qquad
\sum_j \mathrm{lower}_j(x)\prod_{p\in S}\prod_{q\mid p}\chi F_{j,p}(b_{p,q}h_{p,q})\]
are summable (`HasSum`), and the first sum equals \(c\) times the second.
The same scalar \(c\) serves every local test and every finite spherical
variation. At each base place the upper weight is thus the product over the
actual places above it, and the ordinary weight is the product of the
evaluations after the individual base change homomorphisms.

The remaining hypotheses concern a distinguished upper index \(i_0\) and the
ordinary side.

* Uniqueness: an upper index whose characters agree with those of \(i_0\) at
  all places is \(i_0\). Two upper indices with the same character family
  would receive identical weights for every spherical variation, so this
  hypothesis is what allows the distinguished index to be isolated.
* For every \(j\in J\) a cuspidal operator realization `S j` over \(F\) with
  unitary central character and a spectral presentation `D j`, whose local
  component at \(v\) is admissible and irreducible. The cuspidal classes of
  the `S j` are pairwise distinct.
* At cofinitely many places the characters `χU i₀` are the Satake characters
  of the eigenvalues of `P`, and for each \(j\) at cofinitely many places the
  characters `χF j` are the Satake characters of the eigenvalues of `D j`.
* Fixed trace factors: a nonzero scalar \(a\) with
  \(\mathrm{upper}_{i_0}(x)=a\cdot\mathrm{twisted}(x)\) for all \(x\), and
  scalars \(d_j\) with \(\mathrm{lower}_j(x)=d_j\) times the character
  distribution of the component of `D j` at \(v\) on the test `f x`, for the
  whole test family. The nonvanishing of \(a\) permits the division by the
  upper multiplier in the trace identity derived downstream.

## The reduction `to_heckeComparison`

`HasCuspidalSphericalTraceComparison.to_heckeComparison` proves that these
hypotheses give `HasCuspidalHeckeTraceComparison`, the input of
`CuspidalHeckeTraceAssemblyStatement`. It takes the monoid algebras of the
pure arrays and extends the two spectral sums by finite linear
combinations (`pureHeckeTraceWeights`, `pureHeckeCharacterExtension`). The
bounds on the individual characters bound their products. The lower
product respects adjoints because spherical base change commutes with the
adjoint (`unramifiedBaseChangeAdjoint`). Testing one upper coordinate with
the other factors set to the unit recovers its individual character
(`productSphericalCharacter_injective`, in
`Langlands.TraceFormula.PureHeckeTraceWeights`). For each ordinary index \(j\)
whose combined character equals that of \(i_0\), the supplied characters
therefore agree under base change at every upper place above a base place
outside \(B\): the character of \(i_0\) at such an upper place is the
character of \(j\) at the base place composed with the transfer. The two
labelling hypotheses hold on cofinite sets of base places, and the proof
uses their intersection for the fixed \(j\): the base places \(p\notin B\)
where the character of \(j\) is the Satake character of the eigenvalues of
its presentation and, at every place above \(p\), the character of \(i_0\)
is the Satake character of the eigenvalues of the upper presentation. On
this cofinite set the agreement of the supplied characters gives the
residue-degree power identity at every upper place, which is the
arithmetic weak base change relation for the two actual spectra. Nothing
is asserted at a place outside these labelling sets, even when both
eigenvalue systems are defined there. `satakeWeakBaseChangeComparison`
converts the relation to the comparison used by the Hecke package. The uniqueness of
\(i_0\), the lower presentations with their distinct classes, unitary
central characters and local conditions, and the fixed trace factors with
\(a\neq 0\) are carried over to the selected fibre of ordinary indices
whose combined character equals that of \(i_0\).

The reduction does not enumerate the fibre. `cuspidalHeckeTraceAssembly`
does that, and it takes `CyclicCuspidalFiberStatement` as a hypothesis.

## Provenance

This is an internal algebraic reduction. It formalizes the passage from a
supplied uniform trace comparison to a selected Hecke fibre in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Chapter 1, §6.3, identities (6.2) and (6.5),
printed pp. 55–57, and Henniart–Lemaire, *Changement de base et induction
automorphe pour \(\mathrm{GL}_n\) en caractéristique non nulle* (2011),
II.6.10, printed p. 126.

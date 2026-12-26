# The steps of the canonical comparison for a rational prenorm

Labesse, *Stable twisted trace formula: elliptic terms* (2004), states
Lemma IV.2.1 on p. 513: if \(\delta^*\) is a special prenorm for
\(\delta\in L(F)\), there is a canonical isomorphism
\(H^0_{ab}(\mathbb A_F/F, I_\delta\backslash G)\to
H^0_{ab}(\mathbb A_F/F, I^*\backslash G^*)\). The proof is one sentence:
abelianized cohomology is insensitive to inner twistings, and the lemma
follows from Theorem III.4.9. `RationalTransportStatement` in
`RationalTransport` formalizes the lemma. It adds the quasi-semisimplicity
of \(\delta=p\theta\), the comparison of ellipticity, and two
compatibilities of the comparison that later sections use. This module
breaks that statement into steps and states the implication
`RationalTransportReductionStatement` that assembles them. It proves none
of the steps.

Throughout, \(G\) is connected reductive over a number field \(F\), with an
automorphism \(\theta\), a quasi-split chart \(L^*\) and an inner twisting
\(D\) with isomorphism \(\psi\) (`TwistedInnerForm`). \(M\) is a stable
model of the stable centralizer at a geometric point \(q\) of \(G^*\)
(`StableModel`). \(T\) and \(R\) are torus resolutions of the stable
centralizer of \(p\theta\) in \(G\) and of \(M\) (`TorusResolution`). The
comparison map on geometric points is \(g\mapsto w\,\psi(g)\,w^{-1}\).

## The setting (`RationalPrenormData`)

`RationalPrenormData hG D q p w` collects four facts:

1. the hypotheses of `RationalTransportStatement`, namely
   `D.translate w (geometricPoint p) = q`;
2. the existence of a special \(L\)-pair with point \(q\) whose cochain is
   the translated cochain \(w\,u_\sigma\,\sigma(w)^{-1}\);
3. `IsQuasiSemisimple θ p`;
4. `D.IdentifiesInner hG p q w`: \(\operatorname{Int}(w)\circ\psi\) carries
   the stable centralizer of \(p\theta\) onto that of \(q\theta^*\), with a
   Galois discrepancy given by conjugation by points of the latter.

The reduction derives facts 3 and 4 from the first two. Fact 3 comes from
the next statement. Fact 4 is the inner-form assertion of III.4.9
(`SpecialPrenormConclusion`, part of `SpecialPrenormStatement`). Every
other step below assumes all four facts.

## Quasi-semisimplicity (`RationalQuasiSemisimpleStatement`)

If the translate \(w\,\psi(p\theta)\,w^{-1}\) is the point of an
\(L\)-pair, then \(p\theta\) is quasi-semisimple. The point of an
\(L\)-pair preserves a Borel pair of \(G^*\) over \(\bar F\)
(`LPair.quasiSemisimple`). The isomorphism \(\operatorname{Int}(w)\circ\psi\)
over \(\bar F\) carries the action of \(p\theta\) to that of \(q\theta^*\),
so the inverse image of that Borel pair is preserved by \(p\theta\). In
Labesse's text prenorms are only considered for quasi-semisimple elements
(§III.3).

## Ellipticity (`RationalEllipticStatement`)

`IsElliptic hG θ p` holds if and only if `M.Elliptic`. The second condition
says that some split component of the descended stable centralizer is,
through its inclusion into \(G^*\), a twisted split component of \(L^*\)
(`IsSplitComponent`, `IsTwistedSplitComponent`). The stable centralizers of
\(p\theta\) and \(q\theta^*\) are inner forms of each other by fact 4, so
their centres, and the split components of the centres, are identified.
`RationalTransport` refers to this as the ellipticity test of §V.1.

## Alignments and corrections (`RationalAlignmentStatement`, `RationalCorrectionStatement`)

For all torus resolutions \(T\) and \(R\), an alignment
(`TorusResolution.Alignment`) exists for the comparison map, and every
alignment has a correction (`Alignment.Correction`). An alignment comes
from fact 4: \(\operatorname{Int}(w)\circ\psi\) maps the stable centralizer
of \(p\theta\) onto that of \(q\theta^*\). Composed with conjugation by a
point of the latter, it then maps the chosen maximal torus to the chosen
maximal torus, and it lifts to the simply connected covers. A correction
exists because the Galois discrepancy of the alignment is inner, again by
fact 4. These are the choices of tori in §IV.1 (pp. 509–510).

## Independence of choices (`RationalHomotopyStatement`)

Any two transports induced by alignments and corrections for the
comparison map are homotopic (`CoeffComplex.Transport.Homotopy`). Two
alignments differ by a point of the stable centralizer of \(q\theta^*\)
normalizing the maximal torus, and inner automorphisms act trivially on
abelianized cohomology. This is the word *canonical* in IV.2.1. With
`Homotopy.onH0_eq` it implies that all induced transports agree on
degree-zero classes.

## Topology (`RationalContinuityStatement`)

An induced transport is continuous and open on degree-zero classes
(`TorusResolution.ClassH0`). These groups carry the group topology of
`EndoscopicCharacters`, which is coinduced from the adelic points of the
last torus.

## Compatibilities (`RationalAmbientCompatibilityStatement`, `RationalClassCompatibilityStatement`)

An induced transport commutes with the maps from the ambient groups. The
abelianization of \(g\in G(\mathbb A_F)\) (`TorusResolution.HasAmbientAb`)
goes to the abelianization of \(\psi(g)\) with the inner cochain of
`SpecialBracket` (`TorusResolution.HasInnerAb`). An induced transport also
acts on the abelianization of an adelic coset of the stable centralizer of
\(p\theta\) (`TorusResolution.HasAb`), projected to class groups by
`T.tori.projection.onH0`. It carries this class to the class
(`Enlargement.classOf`) of the corresponding point of the space of an
enlargement (`Enlargement.Space`). The correspondence is
`Enlargement.Corresponds` for the change of base point
\(c\mapsto w\,\psi(c)\). These are the two clauses of
`Enlargement.Compatible`. `RationalTransport` records them as the
compatibilities used in V.3.1.

## The reduction (`RationalTransportReductionStatement`)

`SpecialPrenormStatement`, the eight statements above, and the general
statements `TorusResolution.InducedTransportStatement` and
`TorusResolution.InducedBijectiveStatement` of `InducedTransport` together
imply `RationalTransportStatement`. Quasi-semisimplicity gives fact 3, and
III.4.9 then gives fact 4. An alignment, a correction and an induced
transport exist. The transport is bijective, continuous and open, so its
map on \(H^0\) is a topological isomorphism \(C\). Every other induced
transport is homotopic to it and so agrees with \(C\), which gives
`TorusResolution.Canonical`. The compatibilities give
`Enlargement.Compatible`.

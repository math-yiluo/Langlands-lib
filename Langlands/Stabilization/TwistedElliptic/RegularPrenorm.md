# Special prenorms for strongly regular elements

This module states the strongly regular case of the existence and
inner-form assertions in Labesse, *Stable twisted trace formula: elliptic
terms* (2004), Theorem III.4.9, p. 509. The definitions use III.4.1–3,
pp. 503–504. The field has characteristic zero.

Write \(q\) for the coordinate of a quasi-semisimple geometric point
\(\delta^*\) of the quasi-split chart, with \(I=I_{\delta^*}\) and
\(J=J_{\delta^*}\) as in `Prenorm`. `SemiSpecial` asks that \(J(\bar F)\)
be Galois-stable and that

\[
  \zeta_\sigma=q\sigma(q)^{-1}\in Z(J)(\bar F).
\]

Indeed, \(\sigma(\delta^*)=\zeta_\sigma^{-1}\delta^*\), and the formula
for \(\zeta\) makes it a cocycle. In characteristic zero a closed
algebraic subgroup is smooth and determined over the algebraic closure
by its geometric points. Thus the Galois and commutation tests can be
made on these points.

`LPair.Special` requires semi-speciality and innerness of the action of
the cochain \(a\) on \(I\). For each \(\sigma\), some \(c\in I(\bar F)\)
must induce the same conjugation on \(I(\bar F)\) as \(a_\sigma\).
`SpecialPrenorm` asks for a special pair with the prescribed coordinate
which is a prenorm of the rational input.

`DescendsI` requires a closed subgroup of \(G^*\) over \(F\) whose
geometric base change equals the stable centralizer on all test schemes.
`QuasiSplitI` requires such a model with quasi-split identity component.
This is the quasi-split condition for the quasi-connected group of II.1.5,
whose extra components are represented geometrically by central elements.

For an inner twisting \(D\) with group isomorphism \(\psi\),
`SpecialPrenormConclusion` has two parts.

* There exists a special prenorm whose stable centralizer is quasi-split.
* For every special pair that is a prenorm, its stable centralizer descends.
  Each transporter \(x\) realizing the pair gives
  \(e=\operatorname{Int}(x)\psi\) identifying the geometric stable
  centralizers as subgroup schemes, with
  \[
    e(\sigma t)=c_\sigma\,\sigma(e(t))\,c_\sigma^{-1}
    \qquad(t\in I_\delta(\bar F))
  \]
  for a locally constant cochain \(c\) in \(I(\bar F)\).

The latter formulation expands the inner twist in the proof of III.4.9.
One may choose implementers of the conjugations induced by \(a_\sigma\)
separately on each value of the locally constant cochain \(a\).

`RegularPrenormStatement` asserts this conclusion under
`Nonempty (RegularModel θ p)` from `Endoscopy.SimultaneousTransfer.Source`.
The hypothesis requires a preserved geometric Borel pair, commutativity
of the full centralizer and a torus as its identity component. Labesse
distinguishes this case on p. 475. The rational conjugacy argument with
Steinberg's theorem in III.3.1, p. 500, is the input to the admissible
torus construction of III.3.4, p. 501. In the strongly regular case the
connected centralizer lies in the torus of the preserved pair, so \(J\)
is a torus. This explains the specialization to the strongly regular
locus. The module contains the statement only.

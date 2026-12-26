# Compactness of the adelic component quotient

Let \(F\) be a number field and \(H\) a smooth affine group scheme over \(F\),
with identity component \(H^\circ\) (the Library's `identityComponent H`, with
inclusion `identityComponentι H`). The inclusion induces a continuous
homomorphism \(H^\circ(\mathbb A_F)\to H(\mathbb A_F)\). Write \(N\) for its
image (`adelicImage (identityComponentι H)`).

`AdelicComponentCompactStatement` asserts that the coset space
\(N\backslash H(\mathbb A_F)\), with the quotient topology, is compact. In the
Lean file this is `HasCompactOrbit (identityComponentι H)`; the space of cosets
is `Orbit (identityComponentι H)` from
`Langlands.Stabilization.TwistedElliptic.OrbitMeasure`. The statement is
quantified over all number fields \(F\) in a fixed universe and all smooth affine
\(H\) over \(F\).

## Source

The statement is derived from the proof of Labesse (2001), §1.2, Lemma 1.1,
p. 410. Write \(D=\pi_0(H)\) for the finite étale group scheme of components.
Labesse observes there that, for almost every place \(v\), Lang's theorem gives
\(H^1(\mathcal O_v,H^\circ)=1\), and that \(D(\mathcal O_v)\to D(F_v)\) is
bijective. Hence for almost every \(v\) there is an exact sequence

\[
  1\to H^\circ(\mathcal O_v)\to H(\mathcal O_v)\to D(F_v)\to 1 .
\]

Labesse uses this sequence to compare local volumes. For compactness one also
needs the following facts. At every place \(v\), the quotient
\(H^\circ(F_v)\backslash H(F_v)\) injects into the finite set \(D(F_v)\); choose
a finite set \(R_v\subset H(F_v)\) of coset representatives. For almost every
\(v\), the sequence above shows that \(H(F_v)=H^\circ(F_v)H(\mathcal O_v)\). So
there is a finite set \(S\) of places with
\(H(\mathbb A_F)=N\cdot C\), where
\(C=\prod_{v\in S}R_v\times\prod_{v\notin S}H(\mathcal O_v)\) is compact.
Consequently \(N\backslash H(\mathbb A_F)\), the image of \(C\), is compact.
Labesse works with quasi-connected reductive groups. Neither the exact sequence
nor the compactness argument uses reductivity, so the statement is made for every
smooth affine group scheme.

This file states the theorem and does not prove it.

## References

- J.-P. Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*,
  Manuscripta Math. 104 (2001), 407–430; §1.2, Lemma 1.1 and its proof, p. 410.

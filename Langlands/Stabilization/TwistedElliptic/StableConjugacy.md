# Stable conjugacy in a rational chart

The source is Labesse, *Stable twisted trace formula: elliptic terms*
(2004), §III.1, p. 497, especially Definition III.1.1 and Lemma III.1.2.
The module states the lemma and spells out the conjugations used in the
proof of Corollary III.1.3.

Let \(F\) have characteristic zero. A rational origin identifies the
twisted space with a chart for an automorphism \(\theta\) of the connected
reductive group \(G\). Write \(p\theta\) for the point with coordinate
\(p\in G(F)\). The module `StableCentralizer` defines the full centralizer
\(G_p\) as the fixed group of \(\operatorname{Int}(p)\theta\) and \(I_p\)
as the scheme image of the product of the twisted centre and \(G_p^\circ\).
This describes Labesse's stable centralizer for quasi-semisimple elements
by Lemma II.1.4. The statement uses this construction for every \(p\).
The reason for the extension is that conjugation carries the full
centralizer and its identity component to the corresponding groups at
the new point and fixes the twisted centre.

`Geom` uses the coefficient points over \(\bar F\), with the action of
`Gal F` by precomposition on spectra. `geometricPoint` uses the map
induced by \(F\to\bar F\). For \(x\in G(\bar F)\) put

\[
  q=x^{-1}p\theta(x),\qquad a_\sigma=x\sigma(x)^{-1}.
\]

These are `endpoint` and `TwistedConjugacy.boundary`. For rational \(p,q\),
`StablyConjugate` asks for such an \(x\) with \(a_\sigma\in I_p(\bar F)\)
for every \(\sigma\). The condition on \(a_\sigma\) says exactly that
\(I_p(\bar F)x\) is fixed by Galois, since \(x\) and \(\sigma(x)\) then
give the same left quotient point. Accordingly `FixedCosets` imposes the
condition on every representative of the coset. `InCentralizer` singles
out the cosets with a representative in \(G_p(\bar F)\).

`StableConjugacyStatement` asserts that this relation is an equivalence
and that there is a surjection

\[
  H^0(F,I_p\backslash G)\longrightarrow \mathcal S(p\theta)
\]

whose value on every representative has coordinate \(x^{-1}p\theta(x)\).
Its fibre at \(p\theta\) consists precisely of the cosets satisfying
`InCentralizer`, hence is \(H^0(F,I_p\backslash G_p)\).

For every stable transporter, `TransportsSubgroup` specifies that
\(\psi(t)=xtx^{-1}\) carries \(I_q\) to \(I_p\) and \(G_q\) to \(G_p\)
on every test scheme over \(\bar F\). `InnerTransport` supplies the
identity on geometric points

\[
  \psi(\sigma(t))=a_\sigma\,\sigma(\psi(t))\,a_\sigma^{-1}.
\]

Together with membership of \(a_\sigma\) in the stable centralizer this
expresses the inner twist in the proof of III.1.2. The identity is stated
on the whole ambient group since it follows by multiplying out the
definition of \(a_\sigma\).

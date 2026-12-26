# The character comparison for the degree-one obstruction

Write \(A\) for `AmbientClassH1`, \(B\) for `PairQuotient` and
\(f:A\to B\) for `degreeOneMap`. Write \(M\) for
`DegreeOneCokernel`, the group defining \(d(I,G)\) in Labesse,
*Stable twisted trace formula, elliptic terms*, IV.1, p. 511.
All characters here are algebraic homomorphisms into
\(\mathbb C^\times\). The notation \(H^\vee\) means this character
group for an abelian group \(H\).

## The canonical isomorphism

`TorusResolution.degreeOneDual` gives
\[
 M^\vee \simeq \operatorname{im}(B^\vee \xrightarrow{f^*} A^\vee).
\]
Indeed, `degreeOneEquiv` identifies \(M\) with \(f(A)\).
Pullback along \(A\to f(A)\) is injective on characters. Its image
consists of exactly the pullbacks from \(B\). One inclusion follows
by restriction to \(f(A)\), the other by extending a character of
\(f(A)\) to \(B\) using `Topology.exists_complex_character_extension`.
The extension affects only the membership proof in `CharacterImage.inflate`.
This calculation works for arbitrary abelian groups.

## Comparison with the image on components

Let \(\pi:C\to E\) be `CentralDifference.projection`, from the
components of `centralQuotient` to those of `fixedG`. The comparison
is motivated by the map on components following (6.4.13) in
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §6.4, pp. 99–100.
`TorusResolution.projectionEquiv` assumes that \(M\) is finite and
uses the following pairing data.

* A homomorphism \(s:C\to B^\vee\) whose characters separate the
  elements of \(f(A)\) from the identity.
* An injection \(t:E\to A^\vee\).
* The equality \(t(\pi z)(x)=s(z)(f(x))\) for every \(z\in C\)
  and \(x\in A\).

By `CharacterSeparation.eq_top_of_forall_eq_one`, the restrictions
of \(s(C)\) to \(f(A)\) fill its dual. This uses finiteness of \(M\)
alone. Compatibility therefore identifies \(t(\pi C)\) with the
pullback subgroup. Injectivity of \(t\) gives a bijection between
\(\pi C\) and \(M^\vee\). Finally, finite abelian self-duality gives
a **noncanonical** bijection \(\pi C\simeq M\), the order comparison
used by `restrictionIndicesOfPeriods`. The argument constructs neither
the adelic pairings nor the finiteness input.

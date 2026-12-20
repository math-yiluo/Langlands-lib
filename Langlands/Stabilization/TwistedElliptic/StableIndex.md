# Rational and geometric centralizer indices

Labesse, *Stable twisted trace formula: elliptic terms* (2004),
Corollary III.1.3 and its proof, p. 497, distinguish the quotient of
rational points from the rational points of the quotient.
The module states this comparison, including the connecting map used
to count the fibres.

Use the chart and the stable subgroup of `StableConjugacy` over a
characteristic-zero field \(F\). Write \(\Gamma=\operatorname{Gal}(\bar F/F)\)
and \(C=G_p\), \(I=I_p\) for the full and stable centralizers of \(p\theta\).
As in that module, the description by the image of the twisted centre
times the identity component is used for every point. For quasi-semisimple
elements this is Labesse's group by Lemma II.1.4.

For a group scheme \(A\), `GaloisZ1` consists of locally constant
maps \(z:\Gamma\to A(\bar F)\) satisfying
\(z_{\sigma\tau}=z_\sigma\sigma(z_\tau)\). This is the continuity
condition for the Krull topology and discrete coefficient points.
`GaloisH1` takes the quotient by the relation from `TwistedConjugacy`,
where \(z'_\sigma=a^{-1}z_\sigma\sigma(a)\) for a single
\(a\in A(\bar F)\). The class of the constant unit cocycle is the
distinguished point. The map on these sets is induced by postcomposition
on geometric points. In particular `intoFull` induces the map for \(I\to C\).

The three cardinalities have the following meanings.

| Lean name in `Centralizer` | Set counted |
| --- | --- |
| `iota` from `StableCentralizer` | `RationalComponents`, the cosets \(I(F)\backslash C(F)\) |
| `tildeIota` | `FixedComponents`, the set \((I(\bar F)\backslash C(\bar F))^\Gamma\) |
| `j` | `IndexKernel`, the fibre of \(H^1(F,I)\to H^1(F,C)\) over the distinguished point |

`StableIndexStatement` gives a surjection from `FixedComponents` to
`IndexKernel`. By `IsBoundary`, the image of the coset of \(x\) is
represented by a cocycle whose image in \(G(\bar F)\) has value
\(x\sigma(x)^{-1}\) for every \(\sigma\). The statement requires each
fibre to be in bijection with `RationalComponents`. This is the
cardinality argument in the exact sequence of III.1.3, made explicit.
Indeed, right multiplication by \(C(F)\) acts transitively on a fibre
because a change of cochain is absorbed by left multiplication by
\(I(\bar F)\). The stabilizer is \(I(F)\) since \(I\) is normal in \(C\),
as the product of a central subgroup and \(C^\circ\).

The conclusion includes positivity of `tildeIota` and `j` and the equation

\[
  \widetilde\iota_G(p\theta)=\iota_G(p\theta)\,j(p\theta).
\]

The use of positive `Nat.card` excludes infinite sets as well as empty
ones. The statement also gives constancy of \(\widetilde\iota_G\) on a
stable class. The reason is that transport of \(C\) and \(I\) has inner
discrepancy in \(I\), which acts trivially by conjugation on the quotient.

# The steps of the functoriality of special point comparisons

`SpecialPairsStatement` in `SpecialPairs` collects the properties of the
comparisons of relative class groups along identifications of special
points. Labesse, *Stable twisted trace formula: elliptic terms* (2004),
uses them in Definition IV.3.3 (p. 519): two \(L\)-admissible pairs
\((\delta^*,\kappa^*)\) and \((\eta^*,\nu^*)\) are equivalent when an
\(x\in G^*\) induces an equivalence of the special points and carries
\(\kappa^*\) to \(\nu^*\). This requires the canonical isomorphism of
Lemma IV.2.1 (p. 513) on \(H^0_{ab}(\mathbb A_F/F, I\backslash G)\), its
behaviour under composition, and its compatibility with the inner
abelianization and the special coset classes used in V.3.2.

This module states five inputs and the implication
`SpecialPairsReductionStatement`, which derives `SpecialPairsStatement`
from them. All statements quantify over a number field \(F\), a connected
reductive \(G\) with automorphism \(\theta\), a quasi-split chart \(L\)
and an inner form \(D\) (`TwistedInnerForm θ L`). The special data
`SpecialData D` (a special point with its stable model, torus resolution,
enlargement and Tamagawa measure) are those of `SpecialPairs`. For a
conjugator \(y\) the comparison is required to be canonical
(`TorusResolution.Canonical`, in `RationalTransport`) for the map
\(g\mapsto y^{-1}gy\). The module states these results and does not prove
them.

## Identifications (`SpecialIdentifiesStatement`)

For special data \(X\), \(Y\), \(Z\) with points \(q\), \(r\), \(s\):
if `D.Identifies q r y`, then `D.Identifies r q y⁻¹`, and if moreover
`D.Identifies r s z`, then `D.Identifies q s (y * z)`. The relation
`TwistedInnerForm.Identifies` (in `SpecialMeasure`) is stable conjugacy of
special points (`TwistedInnerForm.stable_iff_identifies`) with a
specified conjugator. The statement says that the conjugators can be
inverted and multiplied. Reversing uses the transport
\(I_{r}=y^{-1}I_q\,y\) of stable centralizers when \(r\) is the
conjugate of \(q\) by \(y\). Composing also compares the two special
pairs at the middle point \(r\), which is the uniqueness assertion of
Lemma III.4.4 (p. 504).

## Existence (`SpecialCanonicalStatement`)

For special data \(X\), \(Y\) and a conjugator \(y\) with
`D.Identifies X.point Y.point y`, there is a topological group isomorphism
`C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0` that is canonical for
\(g\mapsto y^{-1}gy\). That is, alignments of the two torus resolutions
along this map exist, every alignment has a correction, every correction
induces a transport of the coefficient complexes, and every induced
transport gives `C` on \(H^0\). This is Lemma IV.2.1 for special points.
`RationalTransportStatement` is the analogue for a rational point and its
special prenorm.

## Composition (`SpecialComposeStatement`)

If `X.Transports Y y C` and `Y.Transports Z z C'` (`SpecialData.Transports`
combines the identification and canonicity), then `C.trans C'` is
canonical for \(g\mapsto (yz)^{-1}g\,(yz)\) from `X.R` to `Z.R`. An
alignment for \(y\) followed by one for \(z\) is an alignment for \(yz\)
(composite torus isomorphisms, conjugating element \(k'\,e_z(k)\)).
Corrections compose too, and the composite induces the composite
transport.

## Ellipticity (`SpecialEllipticStatement`)

If `D.Identifies X.point Y.point y`, then `X.Elliptic ↔ Y.Elliptic`.
Here `StableModel.Elliptic` asks for an equality of split components for
the descended stable centralizer. The conjugation by \(y\) carries
\(I_q\) onto \(I_r\) compatibly with the Galois actions up to inner
automorphisms of \(I_r\).

## Compatibility (`SpecialCompatibleStatement`)

If `X.Transports Y y C`, then `X.Compatible Y y C`. The comparison carries
the images of inner abelianization (`TorusResolution.HasInnerAb`,
`TorusResolution.ambientToClasses`) of an element to each other. It also
carries the class (`Enlargement.classOf`) of a special coset to the class
of every coset related to it by \(y\) (`Enlargement.Related`).

## The reduction (`SpecialPairsReductionStatement`)

The five statements imply `SpecialPairsStatement`. The identity and
inverse laws are not inputs, because uniqueness of canonical comparisons
(`TorusResolution.canonical_unique`) forces them. Every special point is
identified with itself by \(1\). Existence gives a comparison \(C_0\) for
\(1\), and composition shows that \(C_0\circ C_0\) is canonical for
\(1\cdot 1=1\), so \(C_0\circ C_0=C_0\) and \(C_0\) is the identity. For
the inverse, existence along \(y^{-1}\) gives \(C'\). Composition shows
that \(C'\circ C\) is canonical for \(yy^{-1}=1\), so \(C'\circ C\) is
the identity and \(C'=C^{-1}\). The composition law combines the first
and third statements, and the other two clauses are the last two
statements.

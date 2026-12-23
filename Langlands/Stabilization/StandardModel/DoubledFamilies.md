# The doubled pairs on compatible families

The doubled case has two distinguished simple data. The main parameter
has a unique elliptic component, and the generic companion has a single
component. See Arthur, *The Endoscopic Classification of Representations*,
Lemmas 5.2.2 and 5.4.4, pp. 267–268 and 292–294, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
Propositions 6.2.2 and 6.4.5, pp. 163 and 184–185.

`DoubledFamiliesStatement` uses the two projections at $g$ and $d$ of one
system of compatible families. Write $C$ and $C^\vee$ for the two systems
of component terms. The added piece on $Y$ is

$$
\frac18\bigl(\operatorname{levi}(Y_d)-C^\vee.\mathrm{op}(1,Y_d)\bigr).
$$

This is (5.2.12) or the companion contribution of (6.2.10). The ordinary
traces retain their weights, in accordance with the last step of Mok's
proof of (6.2.10). With the Levi form of `CompanionAction` and the
presentation in `FamilyTraces`, `extra` is the term of `FamilyCompanion`
at $1$. Its identification with the trace on the negative subspace in
(5.4.11) or (6.4.21)–(6.4.22) belongs to that companion calculation.

The theorem takes the two geometric weight identities, the elliptic set
and component group hypotheses, and their conversion rules `Weights` from
`EllipticFamiliesStatement`. It uses `CriticalBalance.Identities`, equality
of residual forms away from these two data, genericity of the companion,
the surjection to its test space and the identification of its endoscopic
form at $1$ with the Levi form. `FamilyPlace.Ready` is required **on the
augmented side**. The main weights and the companion weights are $1/8$ and
$-1/8$ before the latter moves to the left.

The Arthur pair records the augmented side and the index `none` of the
added piece. For Mok one also supplies the half weights, the two labels
and the description of the main elliptic set in these labels. Both
constructions preserve the terms, companion projection, Levi form and
place. The unitary conclusion retains both component isomorphisms, so it
can be used from either member of the pair.

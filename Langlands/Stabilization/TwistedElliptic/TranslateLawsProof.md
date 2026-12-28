# Lifted conjugation through the enlargement

`translateLaws` proves `TranslateLawsStatement` from
[SpecialBracketReduction](SpecialBracketReduction.md). These are the
conjugation identities for right translation of a transporter in the
class computation of Labesse, *Stable twisted trace formula, elliptic
terms* (2004), §V.3, pp. 525–526. The proof of `Enlargement.translateLaws`
uses only the torus resolution and enlargement. It applies independently
of the choice of inner form and the specialness hypothesis.

Write $j:L\to H$ for the inclusion, $\pi:C_G\to L$ for the simply
connected cover of the derived subgroup followed by its inclusion, and
$\mathbb B=\bar F\otimes_F\mathbb A_F$. Conjugation of $x\in C_G(\mathbb B)$
by $h\in H(\mathbb B)$ is computed locally for the fppf topology by a section
$k$ of $C_G$ with $h(j\pi(k))^{-1}$ central, after pullback. The central
enlargement case of `liftedConjugation` gives existence, uniqueness, the
two multiplication rules, the formula for a conjugator in the image of
$C_G$, and compatibility with Galois action. `LiftedConjugation.project`
gives the projection identity since the ambiguity commutes with every
section of the image.

For `central_j_section`, use `centralizer_of_comap` with the full subgroup
of $H$. A central section of $L$ centralizes the inverse image of that
subgroup. Its image thus centralizes $H$ on every test scheme. Consequently,
for $h$ in $L(\mathbb B)$ the same $k$ used for conjugation through $\pi$
works through $j\pi$. This proves `enlConj_of_ambientConj` even on the
covering scheme where $k$ is defined.

For a conjugator in the enlarged maximal torus, `enlargementToralLift`
allows $k$ to be chosen in the covering torus. The commutativity of this
torus gives `enlConj_torus`. Finally `commute_constantPoint` handles the
image of a central geometric point. The last conclusion of `enlargementCentre`
says that the image of the centre of $J$ centralizes the connected stable
group in the enlargement. It therefore commutes with the stable cover by
`stableCover_mem`.

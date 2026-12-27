# The torus correction at a geometric transport

The equivalence of endoscopic pairs in Labesse, *Stable twisted trace
formula: elliptic terms*, §IV.3, involves a canonical comparison of
adelic class groups. The matrix equivalence in Kottwitz–Shelstad,
*Foundations of Twisted Endoscopy*, §§2.1 and 7.1, involves conjugating
both the twisted element up to the centre and the Weil extension. This
module gives an internal reduction connecting those two tests.

## Recovering an alignment

Assume `AmbientMarking` at both ends and agreement of the ambient models
on the second full torus. Let $e$ be a geometric isomorphism of the
coinvariant tori and let $d$ be a lift as in `PreIndex.Lift`. The map on
the full tori in $d$ is conjugation in the ambient group. To check this
on schemes, `compare_of_lift` uses equality on geometric points, smoothness
of the source and affineness of the target. The square with the norm maps
commutes by `Lift.target` and the same determination by points for tori.
The ambient dual model gives the corresponding dual conjugation.
Pulling back the norm square and taking the inverse conjugating element
gives $x$ in the ambient dual group with `Aligns` at $e$.

## One variable for both tests

Let $j'$ denote the full target embedding, $s,s'$ the twisted elements,
$\alpha'$ the pullback by the second geometric twist, and $c_w,c'_w$ the
matrix components of the chosen splittings. The aligned conjugators are
exactly $j'(z)x$. Indeed the ratio of two such conjugators centralizes the
marked torus, whose ambient centralizer is the full torus. The element
$D=x s x^{-1}(s')^{-1}$ also belongs to this torus. It lies in the ambient
dual group by the twisted coset condition, and it centralizes the marking
since each twisted element commutes with its own endoscopic dual group.

`TorusCorrection` asks for one $z$ such that, with $y=j'(z)x$,
$$
j'(z)D = c\,j'(\alpha' z)\quad(c\in Z(\widehat G)),\qquad
 y^{-1}c'_w y c_w^{-1}\in\widehat H\quad\text{for every }w.
$$
The first equation rearranges to $ysy^{-1}=cs'$ by the twist compatibility.
The second is the section test in the source endoscopic dual group.
Thus `sectionMatch_iff_correction` characterizes `SectionMatch` at $e$.

## Scope of the character comparison

Assume also common Weil projection and `PreIndex.Functorial` for the two
indices. Then `characterComparison_iff` reduces `CharacterComparison` to
the following assertion. For each canonical transport and each alignment
at its marking, equality of the two adelic characters under transport is
equivalent to `TorusCorrection`. The proof uses uniqueness of the canonical
map. In one direction a canonical transport supplies a lift and hence an
alignment. In the other direction `related_of_markings` and functoriality
supply the canonical transport. The reduced assertion itself, including
its arithmetic content, is not proved here.

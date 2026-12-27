# The abelian boundary condition at a marked equivalence

`MatrixPairing.IsBoundary` isolates a test on abelian groups in the
comparison of Kottwitz–Shelstad, *Foundations of Twisted Endoscopy*,
§§2.1 and 7.1, and Labesse, *Stable twisted trace formula:
elliptic terms*, §IV.3. It is derived here from the matrix definition of
equivalence and the calculation of Weil differences in `MarkedWeil`.

Use the target torus $T$ with quotient $N:T\to T_\theta$. Write
$\alpha=\widehat\theta$ for the pullback by its twist, and
$r:\widehat T\to\widehat T_{\mathrm{sc}}$ for `toScDual`, restriction
along the torus of the simply connected cover. For the projection $p$
from the Weil group, let $w(z)$ denote the contragredient action of
$p(w)$ on dual points. Given $d\in\widehat T$ and
$u:W\to\widehat T$, the boundary test asks for one $z\in\widehat T$ with
$$
r(z d\,\alpha(z)^{-1})=1,\qquad
 z u(w)\, w(z)^{-1}\in\operatorname{im}\widehat N\quad(w\in W).
$$
This formulation makes sense for arbitrary functions $u$. No continuity
or cohomology class of $u$ is required in the definition.

## Matrix interpretation

Let $j'$ be the target full embedding. Assume `AmbientMarking` for the
target and fix an alignment $x$ of the marked embeddings at $e$.
Take $j'(d)=xsx^{-1}(s')^{-1}$ and take $u(w)$ to represent a Weil
difference. `representatives` proves that both choices exist for related
indices and a common Weil projection.

`sectionMatch_iff_boundary` proves the criterion for any such choices.
Every possible aligned conjugator is $y=j'(z)x$. In the ambient dual
model the centre in $j'$ corresponds to $\ker r$, so the first condition
says precisely that $ysy^{-1}$ is $s'$ up to a central factor. For
lifts $(g,w),(h,w)$ realizing the given difference, the image under $j'$
of the second expression is $ygy^{-1}h^{-1}$. Within the full torus,
membership in the endoscopic dual group is membership in the marked
torus, the image of the dual norm. Thus the second condition means that
$(ygy^{-1},w)$ belongs to the target extension. The twisted element
condition already identifies the two connected centralizers under
conjugation. Each fibre is a coset of this kernel, so checking one lift
over each $w$ proves equality of the extensions.

## Application to characters

Under both ambient marking hypotheses, agreement of the ambient models
on the second full torus, equality of projections and `PreIndex.Functorial`,
`characterComparison_iff_boundary` reduces the character comparison to
checking that equality of characters under each canonical transport
detects the displayed boundary. It uses `MarkedLift` and existence of
representatives in the reverse implication. The theorem does not prove
this arithmetic detection property or construct realizations satisfying it.

# A geometric frame from the special alignment

This is the torus calculation used in the proof of the root comparison in Labesse, *Stable twisted trace formula: elliptic terms* (2004), IV.3.4. Given a special alignment, transport its full torus isomorphism into the coordinates of the two admissible triples. The result is conjugation by $y=kx^{-1}$, where $k$ is the image of the target adjustment of the alignment.

Assume that $y^{-1}$ carries the first point $q$ to the second point $r$
under twisted conjugation. Write $\theta$ for the ambient twist. Then
$yq\theta(y)^{-1}=r$, so $\theta(y)=r^{-1}yq$. For an element $t$ of the
first torus this gives

$$
\theta(yty^{-1})=r^{-1}yq\theta(t)q^{-1}y^{-1}r=y\theta(t)y^{-1}.
$$

Here $q$ commutes with $\theta(t)$ in the first torus, and $r$ commutes
with $y\theta(t)y^{-1}$ in the second. Equality on geometric points gives
the square intertwining the torus twists. The induced isomorphism of
coinvariant tori from [MarkedNorm](MarkedNorm.md) and invariance of absolute
root pairs under inner isomorphisms from
[MarkedConjugation](MarkedConjugation.md) give a `MarkedIndex.Frame`.

The lift on covering tori commutes with the maps to the full tori, as do both triple alignments. After composing the two proposed images of a fixed cocharacter with the target covering map, these squares give equality by the defining property of `Frame.move`. Transporting back along the target alignment reduces cancellation to injectivity on cocharacters of the ambient covering map. This proves the matching equality used to compare characters.

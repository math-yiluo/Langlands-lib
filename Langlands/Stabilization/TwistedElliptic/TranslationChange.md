# Change of representative in the translation of a marked datum

Fix a marked matrix pairing $P$ and its ambient marking. A `TranslationChange` between full lifts $M,N$ is a point $t$ of the full dual torus. Its matrix $x$ must conjugate the translated twists up to an ambient central factor and carry each translated Weil representative to the other up to an element of the marked torus.

`exists_translationChange` produces such a point when the total classes agree. By `TorusDual.change_of_class_eq` in `MarkedRealization`, one can change the full coordinates of $M$ to
$$ t d\,\theta(t)^{-1},\qquad t u(w)\,w(t)^{-1} $$
so their relative pair equals that of $N$. Conjugation by $x$ performs these changes because the original twisted matrix and the normal lifts act by the twist and the specified Galois action respectively. The equality on vertices puts the remaining twist discrepancy in the kernel of restriction to the covering torus, hence in the ambient centre. The equality on Weil coordinates puts the other discrepancies in the image of the dual norm by `restrict_eq_iff`, hence in the marked torus.

Conjugation carries the connected centralizer into the new connected centralizer. This follows by mapping the connected component of the identity continuously and canceling the central twist discrepancy. Consequently conjugating a continuous splitting by $x$ gives a continuous splitting in the new cosets. The marked torus already belongs to the new connected centralizer. Applying the same argument with the lifts reversed gives `translationSection_iff`.

For any two sections and a common prescribed parameter, `TranslationChange.isEquivalence` uses the translated Weil representatives themselves as lifts in the two extensions. The parameter can be retained by `translatedCocycle_compare` since the two total classes have equal ambient restrictions. Thus `translatedDatum_of_class_eq` constructs a section and an equivalent datum for the second representative starting from a section for the first. This leaves the initial existence of a continuous section open in general and requires no centralizing reference matrix.

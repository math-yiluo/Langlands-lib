# Restricting rational characters at a twisted point

Let \(G\) be a connected reductive group over a field \(F\) of
characteristic zero. Fix an automorphism \(\theta\) and \(p\in G(F)\).
Write \(I\) for `Centralizer.stable hG θ p`, the subgroup defined in
`StableCentralizer` by the image of the product of the central part
and the identity component of the full twisted centralizer. Its
identification with Labesse's stable centralizer for quasi-semisimple
points is the setting of Labesse, Lemma II.1.4, cited there.

The character map used in the index calculation after Kottwitz and
Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999),
(6.4.14), can be formed directly for this subgroup. Put
\(X=X_F^*(G)\), \(Y=X_F^*(I)\). `twistOnCharacters θ` is the
automorphism \(\sigma=\theta^*\) of \(X\) given by pullback.
`Centralizer.restrictCoinvariants` is the additive map
\[
 r:X_\sigma\longrightarrow Y,\qquad [\chi]\longmapsto\chi|_I .
\]

The maps are `characterTwist` and `Centralizer.restriction` of
[StableRestriction](StableRestriction.md). The proof uses the defining inclusion into the fixed scheme of
\(\operatorname{Ad}(p)\circ\theta\). On characters the inner
automorphism acts trivially by `DominantMultiple.innerIso_hom_comp_character`.
Consequently restriction kills \((\sigma-1)X\), which generates all
coinvariant relations by `Coefficient.twistPowers_ker`. This argument
works for the displayed subgroup at every \(p\).

`restrictCoinvariants_mk` computes \(r\) on a representative, and
`restrictCoinvariants_invariantProjection` computes its composite
with the natural map from \(X^\sigma\). Its image is the image of
ordinary restriction by `restrictCoinvariants_range`. If \(K\) is
the kernel of that restriction, `restrictCoinvariantsKerEquiv` gives
\[
 K/(\sigma-1)X \simeq \ker r .
\]
The projection of \(K\) onto this kernel is surjective by lifting
coinvariant classes. The first isomorphism theorem gives the stated
equivalence, with the denominator written in Lean as the preimage
of \((\sigma-1)X\) in \(K\). No torsion is removed from the character
groups or from the coinvariants.

# The finite twisted trace on a canonical compact quotient

Take an affine connected reductive group \(G\) over a number field \(F\) with compact norm-one rational quotient. Suppose a continuous adelic group automorphism \(\theta\) preserves the norm-one group, its rational subgroup and the canonical rational subgroup. Suppose also that the inverse of the induced automorphism of the norm-one rational quotient preserves the quotient measure. `measurePreserving_canonicalQuotientAutomorphism_symm` transfers this invariance to the canonical measure on the canonical split-centre quotient. `canonicalTwistedIntegratedAction` is the canonical twisted operator: pullback by the inverse automorphism, followed by the integrated right regular action of an integrable test \(f\).

The norm-one representative map preserves the published quotient measures. It intertwines the two twists, since the maps agree on a norm-one representative. In the intrinsic product decomposition of the adelic group, right translation by \((a,n)\) with \(a\) in the positive split centre then corresponds to translation by \(n\). The normalized positive Haar measure and the norm-one Haar measure give the ambient Haar measure in these coordinates. Fubini gives the norm-one test \(f^1(n)=\int_{A_G} f(an)\,da\), `canonicalNormOneTest`, which is continuous with compact support by the full-factor integral construction.

Thus the measure-preserving identification of \(L^2\) spaces intertwines the canonical twisted operator with norm-one twisted convolution by \(f^1\). The canonical compact trace theorem gives trace class before composition with the bounded twist. Operator trace cyclicity gives trace class and equality of traces after transport. `compactTwistedTraceExpansion` then gives `canonicalCompactTwistedTraceExpansion` for every smooth compactly supported adelic test \(f\). The canonical twisted operator is trace class, and a finite family of rational norm-one elements represents the contributing classes for the restriction of \(\theta\) to the norm-one group. For every family of compatible centralizer and quotient measures, the trace is the sum of the twisted orbital integrals of \(f^1\), weighted by the rational centralizer quotient volumes.

## Relation to Clozel's twisted trace formula

The result is a compact-quotient input to Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.3, formula (4.6), printed p. 122, registered as `clozel-1991-selfdual-galois` with SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`. There Clozel takes the restriction of scalars of the units of a division algebra, with \(\theta\) the Galois conjugation defined by a unitary form. He writes \(R\) for its right regular representation on the automorphic \(L^2\) space and \(I_\theta\) for the action of \(\theta\). Formula (4.6) is
\[
\operatorname{trace}(R(\varphi) I_\theta) = \sum_\pi \operatorname{trace}(\pi(\varphi) I_\theta) = \sum_\eta v(U_{\eta,\theta})\, O_{\eta,\theta}(\varphi).
\]
The last sum runs over the rational \(\theta\)-conjugacy classes, and \(U_{\eta,\theta}\) is the twisted centralizer. The operator `canonicalTwistedIntegratedAction` corresponds to \(R(\varphi) I_\theta\), the first expression. The weighted sum in `SimpleTraceGeometricExpansion` has the shape of the last expression. This file does not contain the middle, spectral expression.

The Lean identity differs from (4.6) in three ways:

- \(\theta\) is any continuous automorphism satisfying the hypotheses above, not Clozel's involution.
- The twisted classes, centralizers and orbital integrals are those of the norm-one group, and the test is the normalized positive-centre average \(f^1\) rather than \(f\).
- The formula holds for every family of Haar and counting measures compatible with the norm-one Haar measure. Clozel normalizes the ambient and centralizer measures by Tamagawa measures as in §4.2, formula (4.2), so that \(v(U_{\eta,\theta})\) is a Tamagawa volume.

Specializing \(\theta\) to Clozel's involution of the division units is a separate step. So is comparing the compatible measures and the norm-one orbital integrals of \(f^1\) with Clozel's Tamagawa-normalized volumes and orbital integrals. This file carries out neither.

The kernel calculation is the compact-quotient case of the simple twisted trace formula in Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Corollary 18.5.1, formula (18.36), printed p. 488 (PDF p. 495), registered as `getz-hahn-2024-automorphic-representations` with SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. Its twisted action, twisted centralizer and inverse pullback \(I_\theta\) are (18.30), (18.31) and (18.33), printed pp. 486–487.

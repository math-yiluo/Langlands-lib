# Measures on the two adelic twisted orbits

`orbitMeasure` proves `OrbitMeasureStatement`. Write \(I\) for the stable
centralizer of the rational quasi-semisimple twisted point \(p\theta\) in
a connected reductive group \(G\) over a number field \(F\). The quotient
\(I(\mathbb A_F)\backslash G(\mathbb A_F)\) occurs in the orbital integral
of Labesse, *Stable twisted trace formula: elliptic terms* (2004), §V.1,
p. 523. We also consider \(I^\circ(\mathbb A_F)\backslash I(\mathbb A_F)\)
for the algebraic identity component \(I^\circ\). On both quotients the
assertion concerns every choice of the two Haar measures.

## The fixed tangent image

Let \(a=\operatorname{Int}(p)\circ\theta\), and let \(C\) be the full
fixed subgroup of \(a\). The inclusions `neutral_le_stable` and
`stable_le_full` give

\[
 C^\circ\subseteq I\subseteq C.
\]

Passing to the identity component of a smooth representative preserves its
tangent image (`SubgroupFunctor.IsRepresentedBy.lie_eq_range_identityComponent`).
Consequently the tangent image of \(I^\circ\to G\) is exactly the tangent
space of the fixed subgroup. On dual-number points its defining condition
is \(da(X)=X\). This proves `range_eq_fixed` for any such intermediate
subgroup. The inclusions suffice here, so the proof does not use the
quasi-semisimplicity hypothesis separately.

`Lie.adjointDeterminant_eq_zero_of_fixed` now applies to the composite
\(I^\circ\to I\to G\). It computes adjoint traces in the fixed Lie
algebra and uses the smooth kernel of the determinant character to prove
\(\det(\operatorname{Ad}_{I^\circ})=1\). The local modular character
formula and the adelic comparison with the idele norm of this character
therefore make \(I^\circ(\mathbb A_F)\) unimodular.

## Compactness and the two integration formulas

`adelicComponentCompact` gives compactness of the second quotient. As
explained in `ComponentCompactProof`, the map to the finite étale component
group has geometrically connected fibres. Adelic openness identifies the
coset space with an open, hence closed, subgroup of the compact group of
adelic points of the component group. The use of integral points outside a
finite set is incorporated in the adelic spread results. Compare the
integral lifting argument in Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes* (2001), §1.2, proof of Lemma 1.1, p. 410.

The rest uses the lemmas of `OrbitMeasureReductionProof`. The adelic image
of the identity component is normal, and both inclusions give closed
embeddings by `AdelicGroupPoints.isClosedEmbedding_map`. The modular
character of \(I(\mathbb A_F)\) restricts to the trivial character on the
normal image. Compactness of the coset space then forces triviality on all
of \(I(\mathbb A_F)\), by `modularCharacter_eq_one_of_normal`. The ambient
\(G(\mathbb A_F)\) is unimodular by reductivity.

For each inclusion `hasOrbitMeasures_of_modularCharacter` transports the
specified subgroup Haar measure to the actual image by `onImage`. With
both modular characters trivial, quotient integration gives a unique
compatible Borel measure for this pair of Haar measures. This includes the
right action and the Weil integral formula in `IsOrbitMeasure`.

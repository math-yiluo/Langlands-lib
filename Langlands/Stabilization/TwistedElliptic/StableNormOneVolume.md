# Passing finite volume to the norm-one subgroup

Let \(i:C\hookrightarrow I\) be a closed immersion of smooth affine groups
over a number field, with \(C\) connected. Write \(j\) for the inclusion
on norm-one adelic points. Suppose an algebraic map \(\pi:I\to Q\) of
groups has adelic kernel the image of \(i\), and that the quotient by this
image is compact. The application uses the identity component and its
finite étale quotient from `ComponentCompactProof`.

Two further hypotheses control the passage to norm one. The induced map
from the real character dual of \(C\) to that of \(I\) is injective, and
a `StripChart` for \(I\) has lifts in the image of \(i\).

* By functoriality of the character logarithm and injectivity on duals,
  any adelic point of \(C\) whose image has norm one already has norm one.
  Thus the image of \(j\) is the kernel of \(\pi\) restricted to norm one,
  in particular normal (`mem_normOneRange_iff`).
* The continuous map `StripChart.normPart` multiplies each point on the left
  by the inverse of a chart lift and hence preserves its projection under
  \(\pi\). It descends to a continuous map from the full quotient to the
  norm-one quotient. Every norm-one point gives a preimage of its class,
  so compactness passes to the latter (`compactSpace_normOneRange`).

`normOneFiniteVolume_of_stripChart` applies the closed normal inclusion
result of `CocompactCovolume`. The norm-one inclusion is a closed embedding
by the closed immersion theorem on adelic points and closedness of the
norm-one subgroup. Rational points map to rational points by naturality.
The connected case `normOneRationalQuotientFiniteVolume` supplies finite
covolume for \(C(F)\), giving finite covolume for \(I(F)\) in the norm-one
adelic group. `normOneFiniteVolume_of_identityComponent` specializes to
\(C=I^\circ\) using the kernel description and compactness proved in
`ComponentCompactProof`.

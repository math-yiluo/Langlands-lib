# Tensor factors after translation between conjugate Levi subgroups

`RGroup.WeylTranslatedTensorStatement` is the translated form of the
internal common-Levi result `RGroup.WeylTensorStatement`. Take a reductive
group over a nonarchimedean local field, a cocharacter presenting the Levi,
an inducing object with the data of `LeviNormalization`, a compact open
subgroup $K$, and $g\in K$. The source parabolic has this Levi and the
target parabolic has the conjugate Levi. Both presentations use $K$.

For an `ActualConjugateLeviCoherence.ActualComparison` between these data,
the comparison at any unitary character $z$ is a tensor product of two
linear maps. The target character is `unitaryConjugateParameter` applied
to $z$. The source and target tensor identifications are the actual
positive-Levi product-induction equivalences. The first map acts on the
induction of the twist and the second on the induction of its smooth dual.

This conclusion uses the specification by left translation, inducing
transport and a regular common-Levi comparison. It gives a pair of factors
at each point, leaving the individual scalar normalizations unspecified.

# Restricting a torus centralizer

Let $j:H\to G$ be a closed inclusion of group schemes over a field with
$H$ connected reductive. Suppose the dynamic centralizer of a cocharacter
$z$ of $H$ in $G$ is the image of a torus $T$. Then the inverse image of
$T$ under $j$ is a maximal torus of $H$.

The proof of `WeylRestriction.containing` takes the torus image of $z$ and
extends it to a maximal torus $S$ of $H$. In `preimage`, the commutativity of
$S$ puts $S$ in the inverse image. Conversely every point in the inverse image
centralizes $S$ after arbitrary change of test scheme. Indeed both images in
$G$ lie in $T$, and the inclusion $j$ is monic. Now use the self-centralizing
property of a maximal torus in a connected reductive group. This identifies
the whole inverse image as a subgroup functor.

Over an algebraically closed field `pair` takes a cocharacter of $H$ whose
centralizer is a maximal torus. The cocharacter factors through its own
centralizer and is regular there by the torus centralizer criterion. Hence its
dynamic parabolic is a Borel subgroup by `regularCocharacterBorel`, and the
inclusion of the centralizer in the parabolic gives the Borel pair.

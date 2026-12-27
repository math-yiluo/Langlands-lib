# The norm on geometric cocharacters and dual torus points

Let \(i:V\to T\) be the closed embedding of the image of \(1-\theta\)
and \(n:T\to T_\theta\) the fppf quotient by this image, as in
`EndoscopicPair`. Write \(X\) for geometric cocharacters.
`cocharacterMap_image_injective` and `cocharacterMap_norm_eq_zero`
give exactness of
\[
  0\longrightarrow X(V)\xrightarrow{X(i)}X(T)
  \xrightarrow{X(n)}X(T_\theta)
\]
at the first two lattices. Indeed, the closed immersion remains a
monomorphism after base change, and its image is the kernel of the
base-changed norm. A cocharacter killed by the norm therefore lifts
through the closed immersion. Conversely every such lift composes to
the trivial map.

`dualNorm` pulls complex characters back along \(X(n)\).
`mem_dualNorm_range` says that a point of the dual torus lies in this
image exactly when it is trivial on \(X(i)X(V)\). By exactness the
character descends to the quotient of \(X(T)\) by the kernel of
\(X(n)\). The map from this quotient into \(X(T_\theta)\) is injective,
so `exists_complex_character_extension` extends the descended character.
This argument requires no surjectivity at the last lattice.

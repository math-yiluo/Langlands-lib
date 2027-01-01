# The connected order and the torus quotient

`order_eq` proves equality of the connected orders for a connected reductive
$B$ with simply connected derived group $D$ and its quotient torus $H$. The
comparison works with the two identity-inclusion resolutions witnessing the
orders. For the denominator use `card_sha`. For the numerator we identify the
cardinalities of both ambient cohomology groups with that for the complex
having just the adelic classes of $H$ in degree $-1$.

In a resolution of $B$, the chosen derived group is isomorphic to $D$ by
uniqueness of a representing object. Thus its simply connected cover is an
isomorphism. The maximal torus $T$ in the resolution surjects onto $H$ by the
surjectivity of derived-subgroup times maximal-torus multiplication. This
morphism is flat by the theorem for surjective homomorphisms of tori, and
locally of finite presentation by smoothness of the tori over the field.
Its kernel is exactly the closed copy of $T_{\rm sc}$, by testing on all
schemes and using the preimage and commutativity conditions of the resolution.

`class_exact` checks exactness on the geometric adelic points modulo the
diagonal. Closed inclusions reflect diagonal points, geometric adelic points
lift by `wide_lift`, and when the image is diagonal we remove a diagonal lift
by `geom_lift` to obtain an actual kernel element. `project_bijective` now
applies, using local constancy of the Galois orbits on adelic classes.
For $H$ the same argument applies to the identity quotient because its derived
group is trivial and simply connected.

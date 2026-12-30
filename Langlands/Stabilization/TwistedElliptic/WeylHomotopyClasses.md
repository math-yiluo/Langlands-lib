# The Weyl homotopy on adelic classes

`FixedTate.onClasses` in [FixedTateClasses](FixedTateClasses.md) evaluates
a morphism of geometric tori on geometric adelic points modulo diagonal
points. The evaluation respects composition, addition, Galois conjugation
and the maps `Adelic.classMap` for morphisms defined over the ground field.
Here `onClasses_id` evaluates the identity on representatives and
`onClasses_sub` deduces the subtraction formula from additivity.

`trivial_of_split` takes a lift with a decomposition as in
[WeylHomotopy](WeylHomotopy.md), any correction of this lift, and a
locally constant family $K_\sigma$ descending the difference of the
first corrections. Let $h=Hr$ and retain $k$ from the decomposition.
The homotopy maps on the three coefficient groups are the evaluations
of $h,k$, and the family $d_\sigma(z)=K_\sigma(\sigma z)$ on classes.
The last family is locally constant for each $z$ by local constancy of
both the family of morphisms and the orbit map of $z$.

`onClasses_eq`, `onClasses_act` and `onClasses_U` read the conditions
of `PreIndex.Lift.Induces` on classes. The maps on the three terms
are the evaluations of $a,b,c$. The three corrections on classes are
$Z_\sigma(\sigma r(y))$, $V_\sigma(\sigma z)$ and
$W_{\sigma,\tau}(\sigma\tau z)$. Thus the equations of `chain` and
`higher` give precisely the six identities in
`CoeffComplex.Transport.onH0_eq_of_homotopy` for comparison with the
identity transport. In particular the last correction on classes is

$$
\frac{d_{\sigma\tau}(z)}{\sigma(d_\tau(z))\,d_\sigma(\tau z)}.
$$

The resulting equality on degree-zero classes and `onH0_refl` give the
claimed pointwise identity.

# The adelic localization kernel of a product

The pointed set used here is `ShaOne G`. It consists of locally constant
nonabelian degree-one classes whose diagonal image becomes trivial over
\(\overline F\otimes_F\mathbb A_F\). For a number field \(F\) and two
group schemes \(G,H\) over \(F\), `ShaOne.productEquiv` identifies

\[
  \operatorname{ShaOne}(G\times H)
     \simeq \operatorname{ShaOne}(G)\times\operatorname{ShaOne}(H).
\]

The forward map consists of the maps on classes induced by the two
projections. This result uses the definition of the adelic kernel
directly, so neither smoothness nor connectedness enters the argument.

The group isomorphism on points of a product applies both to geometric
points and to geometric adelic points. For injectivity on Galois
cohomology, take two cocycle representatives. If both projected pairs
are cohomologous, pair the two conjugating elements. Projecting the
coboundary equation gives exactly the two given equations, since the
projection maps commute with Galois action.

For surjectivity, pair representative cocycles. Pairing preserves local
constancy, and the two projections check the cocycle identity. Pair
their adelic trivializations as well. The diagonal map and the action on
the adelic coefficients commute with each projection by associativity of
composition. Hence the paired trivialization witnesses the required
adelic equation. The projections recover the two initial classes.

`ShaOne.card_product` takes the cardinality of this equivalence using
`Nat.card`. This equality alone makes no assertion of finiteness.

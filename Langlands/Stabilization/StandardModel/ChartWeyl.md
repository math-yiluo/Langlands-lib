# Weyl signs in a matrix chart

`ChartWeyl.Data` records the integral datum, simple system and character action of the normalizer in the neutral group supplied by `MatrixWeylStatement`. The chart is that of a based torus of the original group. Idempotence of the neutral component makes it a based torus of the neutral group as well. `action_eq` identifies this action with any change of the same chart by the same normalizing element by separation of characters.

`Data.sign_det` computes the sign of a root map whose underlying lattice automorphism belongs to the reflection group. The simple-reflection lemmas of `SimpleReflectionWords` imply that exactly the reflecting simple root changes from positive to negative. Its sign is therefore minus one by `RootMap.sign_eq`. Every Weyl element is a word in simple reflections, so `RootMap.sign_trans` gives the parity of the word length. The determinant computation `det_word` gives the same parity.

# Lifting from a contractible space through a surjective covering

`exists_coveringLift_of_contractible` states that if `p : E → X` is a
surjective covering map and `A` is contractible, then every continuous map
`f : A → X` has a continuous lift `F : A → E` with `p ∘ F = f`.

The proof uses a contraction of `A` to a point `a`. Composing its inverse
homotopy with `f` gives a homotopy from the constant map at `f a` to `f`.
Surjectivity of `p` supplies a lift of the constant value. Mathlib's homotopy
lifting theorem for covering maps (`IsCoveringMap.liftHomotopy`) lifts the
homotopy starting from this constant lift. Its value at the final time is the
required lift.

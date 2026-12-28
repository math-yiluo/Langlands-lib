# Fixed characters and restriction

The torus change acts on the lattice with order dividing the order of its conjugating element. Iteration of its two defining identities proves this. Restriction of characters onto a subtorus is surjective since the coordinates of the subtorus are regular in matrix entries and inverse entries. Pulling the same polynomials back to the larger torus puts each coordinate in the span of restricted characters, so linear independence gives a single character extending it.

On a regular slice, two invariant characters agreeing on the slice agree everywhere. They are both trivial on the displacement subgroup, which together with the slice generates the ambient torus by `RegularSlice.decompose`.

Take a linear section of restriction and sum its translates by the cyclic action. The resulting invariant lift restricts to multiplication by a positive integer, so is injective. Together with injectivity of restriction on invariants this gives equality of ranks without requiring every slice character to have an invariant integral extension.

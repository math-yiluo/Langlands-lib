# Haar normalization for integrated actions on a direct product

## Setting

Let `P`, `Q` and `G` be locally compact, second-countable topological groups with
their Borel measurable structures, and let `D : P × Q ≃ G` be an isomorphism of
topological groups. Fix left Haar measures `dp` on `P`, `dq` on `Q` and `dg` on `G`.

## The scale

The pushforward `D₊(dp × dq)` is again a left Haar measure on `G`. By uniqueness of
Haar measure it is a positive multiple of `dg`. `productHaarScale D dp dq dg` is this
multiple, defined as Mathlib's `Measure.haarScalarFactor` of the two measures. Thus

`D₊(dp × dq) = c · dg` with `c = productHaarScale D dp dq dg`.

`productHaarScale_pos` proves `c > 0`, and `map_productHaar_eq_smul` proves the measure
identity.

## The integral identity

Let `E` be a complex Banach space and `π : G → End(E)` a homomorphism into the bounded
complex-linear operators. Assume `π` acts by isometries, `‖π(g) x‖ = ‖x‖`, and that every
orbit map `g ↦ π(g) x` is continuous. Let `f : G → ℂ` be integrable for `dg`. Let
`a : P → ℂ` and `b : Q → ℂ` with `b` integrable for `dq`, and suppose
`f(D(p, q)) = a(p) b(q)` for all `p` and `q`. Then `productHaarScale_smul_integral`
states that for every `x ∈ E`

`c · ∫_G f(g) π(g) x dg = ∫_P a(p) π(D(p, 1)) (∫_Q b(q) π(D(1, q)) x dq) dp`.

The inner Bochner integral is over `Q` and the outer one is over `P`.

## Proof

The integrand `g ↦ f(g) π(g) x` is integrable because `f` is integrable and `π` acts by
isometries. Multiplying the measure by `c` and changing variables along `D` turns the
left side into an integral over `P × Q` for `dp × dq`, and Fubini's theorem writes it as
an iterated integral. Since `D(p, q) = D(p, 1) D(1, q)`, the integrand at `(p, q)` is
`a(p) π(D(p, 1)) (b(q) π(D(1, q)) x)`. The function `q ↦ b(q) π(D(1, q)) x` is integrable
for `dq` because `b` is integrable and the operators are isometries. The bounded operator
`π(D(p, 1))` therefore commutes with the inner integral.

In a comparison of two adelic groups, one Haar measure can be transported between their
isomorphic complements, and the ramified factors keep their prescribed local measures.
The scale then records how the resulting product measure differs from the ambient Haar
measure.

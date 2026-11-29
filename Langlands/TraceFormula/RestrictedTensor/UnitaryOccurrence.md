# Hilbert-space isotypy from a unitary occurrence

`boundedIntertwiners σ π` denotes the bounded operators `T` with `T ∘ σ g = π g ∘ T` for all
`g` (a Library definition).

## Joint continuity

`continuous_unitaryAction`: let `σ` be an action of a group `M` carrying a topology on a
complex normed space `H` by norm-preserving bounded operators with continuous orbit maps `g ↦ σ g x`.
Then `(g, x) ↦ σ g x` is continuous on `M × H`.

## Totality of the intertwiner ranges

`span_boundedIntertwiners_eq_top`. Let `π` be an action of a group `A` on a complex inner
product space `E` by bounded operators, `ι : M → A` a group homomorphism and `σ` an action of
`M` on a complex inner product space `H` by bounded operators. Assume:

* every `a ∈ A` can be written `a = ι y · c` with `c` commuting with every `ι y'`;
* every closed `π`-invariant subspace of `E` is `0` or `E`;
* there is a nonzero `J ∈ boundedIntertwiners σ (π ∘ ι)`.

Then the span of the ranges of all `T ∈ boundedIntertwiners σ (π ∘ ι)` is dense in `E`.

Proof. The closure of the span is closed and contains the range of `J`, so it is not `0`. It
is `π`-invariant: for `a = ι y · c` and an intertwiner `T`, the operator `π c ∘ T` is again an
intertwiner because `c` commutes with `ι M`, and
`π a (T x) = π (ι y) (π c (T x)) = (π c ∘ T) (σ y x)`. Hence the closure is `E`. This is the
isotypic restriction to a factor of a split group described in G. B. Folland, *A Course in
Abstract Harmonic Analysis*, 2nd ed. (2015), Theorem 7.17, printed p. 237.

## Isotypy

`unitary_isotypy`. Let `π`, `σ`, `τ` be actions of a group `M` on complex Hilbert spaces `E`,
`H`, `K` by bounded operators preserving the inner products. Assume that `σ` and `τ` are
topologically irreducible (`IsTopologicallyIrreducible`), that the span of the ranges of all
`T ∈ boundedIntertwiners σ π` is dense in `E`, and that there is a nonzero
`D ∈ boundedIntertwiners τ π`. Then there is a surjective linear isometry `U : K → H` with
`U ∘ τ g = σ g ∘ U` for all `g`.

Proof. By density there is `T ∈ boundedIntertwiners σ π` with `T* ∘ D ≠ 0`: otherwise every
`D x` is orthogonal to all ranges of the `T`, hence `D x = 0`. The adjoint of an intertwiner of
inner-product-preserving actions is an intertwiner (`adjoint_mem_boundedIntertwiners`), so
`S = T* ∘ D` is a nonzero bounded intertwiner from `τ` to `σ`. Its Gram operator `S* ∘ S`
commutes with `τ` and is a scalar by Schur's lemma (`exists_eq_scalar_of_unitary_commute`), so
`‖S z‖ = ‖S‖ · ‖z‖` and `‖S‖⁻¹ · S` is a linear isometry intertwining `τ` and `σ`. Its range is
closed, `σ`-invariant and nonzero, hence all of `H` by irreducibility of `σ`. This is the
argument of Folland, Theorem 3.5(b), printed p. 77.

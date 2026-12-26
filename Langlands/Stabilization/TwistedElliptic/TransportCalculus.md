# Identity, composition and homotopies of cochain transports

The module `CochainTransport` defines a transport `CoeffComplex.Transport D E`
between two three-term coefficient complexes: a chain map `(a,b,c)` that is
Galois-equivariant only up to the homotopies `U_σ : B → A'`, `V_σ : C → B'` and
a second homotopy `W_{σ,τ} : C → A'`, together with the map `onH0` it induces
on degree-zero hypercohomology. This module supplies the elementary calculus of
these transports. It is standard homological algebra: composition of maps of
complexes up to coherent homotopy, and invariance of the induced map in
cohomology under chain homotopy. It is used for the comparison of adelic-class
complexes in the transports of Labesse, *Stable twisted trace formula: elliptic
terms* (2004), §§IV.2–IV.3, where a geometric isomorphism of tori is
Galois-equivariant only up to the corrections recorded by `U`, `V` and `W`.

## Identity and composition

`Transport.refl D` is the identity chain map with trivial homotopies;
`onH0_refl` shows that it induces the identity of `D.H0`.

`Transport.comp φ ψ` composes `φ : D.Transport E` with `ψ : E.Transport H`. The
chain map is the composite `(ψ.a ∘ φ.a, ψ.b ∘ φ.b, ψ.c ∘ φ.c)` and the
homotopies are

- `U_σ = ψ.a ∘ φ.U_σ · ψ.U_σ ∘ φ.b`,
- `V_σ = ψ.b ∘ φ.V_σ · ψ.V_σ ∘ φ.c`,
- `W_{σ,τ} = ψ.a ∘ φ.W_{σ,τ} · ψ.U_σ ∘ φ.V_τ · ψ.W_{σ,τ} ∘ φ.c`.

The cross term `ψ.U_σ ∘ φ.V_τ` is forced by the formula for `Transport.triples`.
The six identities of the composite follow from those of `φ` and `ψ` and
the commutation of their squares. After simplification, `ac_rfl` proves
`actA`, `actB` and `actC` by associativity and commutativity. For `actU`,
`actV` and `actW`, the proof switches to additive notation and uses `abel`.
Local constancy of the cross term in the pair
`(σ,τ)` is `isLocallyConstant_pair`. `comp_triples` shows that the map on
triples of the composite is the composite of the maps on triples, and
`onH0_comp` gives `(φ.comp ψ).onH0 = ψ.onH0 ∘ φ.onH0`.

`Map.toTransport` views an equivariant cochain map (`CoeffComplex.Map`) as a
transport with trivial homotopies, and `onH0_toTransport` shows that the two
induced maps on `H0` agree.

## Homotopy invariance

`onH0_eq_of_homotopy` compares two transports `φ, ψ : D.Transport E`. Suppose
that `h : D.B → E.A`, `k : D.C → E.B` and each `K_σ : D.C → E.A` for `σ ∈ Γ`
are group homomorphisms. For each `z ∈ D.C`, require the function
`σ ↦ K_σ(z)` to be locally constant. Assume the following identities.

- `ψ.a = φ.a · h ∘ f`, `ψ.b = φ.b · f ∘ h · k ∘ g`, `ψ.c = φ.c · g ∘ k`,
- `ψ.U_σ(y) = φ.U_σ(y) · σ(h y) / h(σ y) · K_σ(g y)`,
- `ψ.V_σ(z) = φ.V_σ(z) · σ(k z) / k(σ z) / f(K_σ z)`,
- `ψ.W_{σ,τ}(z) = φ.W_{σ,τ}(z) · K_{στ}(z) / (σ(K_τ z) · K_σ(τ z))`.

Here `f` and `g` denote the differentials and `σ` the actions of the relevant
complex, as in the Lean statement. Then `ψ.onH0 = φ.onH0`. The maps `h` and `k`
need not be equivariant. For a cycle `(a,b,c)` of `D` the proof shows that
`ψ.triples (a,b,c) / φ.triples (a,b,c)` is the total boundary of the pair
`(σ ↦ h(b σ) · K_σ(c)⁻¹, k c)`, using the cocycle equations
`σ(b τ) · b σ = f(a(σ,τ)) · b(στ)` and `σ c = g(b σ) · c`. In the first
boundary coordinate, multiplicativity gives
`K_σ(τ c) = K_σ(g(b τ)) · K_σ(c)`. When `h = k = 1`, the underlying chain
maps agree and the criterion still requires a family of homomorphisms `K_σ`
with the stated local constancy and comparison identities. The case `K = 1`
is an ordinary chain homotopy, corrected by the Galois action.

## Continuity for coinduced topologies

`continuous_of_coinduced` states that a homomorphism out of a group with the
group topology `GroupTopology.coinduced b` is continuous once its composite with
`b` is continuous. This is the universal property of the coinduced group
topology, the finest group topology making `b` continuous. It applies to the
degree-zero classes of the pre-endoscopic complexes, whose topology
`EndoscopicTorus.preTopology` is coinduced by the edge map from the adelic
points of the degree-zero torus.

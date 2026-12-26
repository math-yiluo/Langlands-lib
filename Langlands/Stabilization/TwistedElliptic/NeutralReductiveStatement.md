# The neutral twisted centralizer of a quasi-semisimple point is reductive

`Langlands.Stabilization.TwistedElliptic.NeutralReductiveStatement` is a proposition
definition (a `def` returning `Prop`). This module states it and does not prove it.

## The statement

Let `K` be a field of characteristic zero, `H` a group scheme over `K` with
`IsConnectedReductive H`, `a : H ≅ H` an automorphism and `y ∈ H(K)` a rational point (an
element of `rationalPoints H`) such that `IsQuasiSemisimple a y` holds: after extension of
scalars to an algebraic closure, the automorphism `Int(y) ∘ a` preserves a Borel pair. Then
`IsConnectedReductive (OrbitalSign.neutral a y hH)`.

Here `OrbitalSign.neutral a y hH` (module `Langlands.Stabilization.TwistedElliptic.OrbitalSign`)
is the identity component of the full fixed-point group of `Int(y) ∘ a`, the group whose
points are the `x` with `x⁻¹ y a(x) = y`. The hypothesis `hH : IsConnectedReductive H` only
enters the definition of this group.

The universe of `K` is the universe parameter `u` of the statement.

## Sources

- R. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999),
  §1.1, Theorem 1.1.A(1), printed p. 13: for an automorphism `θ`, defined over a field of
  characteristic zero, of a connected reductive group `G`, if `θ` is quasi-semisimple then the
  identity component `G^1` of the group of fixed points of `θ` is reductive. Kottwitz and
  Shelstad attribute the theorem to Steinberg. They call `θ` quasi-semisimple when its
  restriction to the derived group is semisimple, and note that in characteristic zero this
  holds if and only if `θ` preserves a pair `(B, T)` of a Borel subgroup and a maximal torus in
  it.
- R. Steinberg, *Endomorphisms of linear algebraic groups*, Memoirs of the AMS 80 (1968),
  §§8–9, the source Kottwitz and Shelstad cite for the theorem and for this equivalence.

## Why it is true

This is Theorem 1.1.A(1) of Kottwitz and Shelstad applied to the automorphism `Int(y) ∘ a` of
`H`, defined over `K`. The hypothesis `IsQuasiSemisimple a y` says that this automorphism
preserves a pair `(B, T)` over an algebraic closure, which is quasi-semisimplicity in their
sense. Their `G^1` is the identity component of the fixed-point group, which is
`OrbitalSign.neutral a y hH`. In characteristic zero the fixed-point group scheme is smooth
(Cartier's theorem), so the group-scheme identity component used in the Library is the
algebraic group `G^1` of the source.

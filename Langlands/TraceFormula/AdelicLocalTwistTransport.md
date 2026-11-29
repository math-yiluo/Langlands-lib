# Local factors of an adelic group-scheme automorphism

Module `Langlands.TraceFormula.AdelicLocalTwistTransport`, namespace
`Langlands.TraceFormula.AdelicGroupAutomorphism`. It contains one definition and two theorems
(and one private lemma):

- `localAdelicAut F a i : PlaceGroupPoints F G i ≃ₜ* PlaceGroupPoints F G i`;
- `adelicAut_ofPlace`;
- `atPlace_adelicAut`.

## Setting

`F` is a number field, `G` an affine group scheme over `Spec F`, `a : Aut G` an automorphism of
`G` and `i : Place F` a place. `adelicAut F a` is the continuous automorphism of `G(𝔸_F)`
induced by `a` (module `Langlands.TraceFormula.AdelicGroupAutomorphism`). `ofPlace F G i`
inserts a point of `G(F_i)` at the place `i`, with identity coordinates elsewhere (module
`Langlands.Global.AdelicLocalInclusion`), and `atPlace F G i` is the projection to `G(F_i)`
(module `Langlands.Global.AdelicGroupLocalPoints`).

## Statements

- `localAdelicAut F a i` is the map `x ↦ atPlace F G i (adelicAut F a (ofPlace F G i x))`: the
  action of `a` on the local factor at `i`, read off by inserting and then projecting. Its
  inverse is the same construction for `a⁻¹`. It is a group isomorphism and a homeomorphism.
- `adelicAut_ofPlace`: `adelicAut F a (ofPlace F G i x) = ofPlace F G i (localAdelicAut F a i x)`
  (compatibility with insertion).
- `atPlace_adelicAut`: `atPlace F G i (adelicAut F a g) = localAdelicAut F a i (atPlace F G i g)`
  for every `g ∈ G(𝔸_F)` (compatibility with projection).

These are the two compatibility hypotheses on a local twist `θv` in the twisted clause of
`Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationStatement`; the lemmas
supply them with `θv = localAdelicAut F a (.inr v)` for the adelic twist `Θ = adelicAut F a`.
Neither lemma needs `a` to have finite order or to preserve a measure.

## Proof

Equality of adelic points of an affine group scheme can be tested at every place
(`ext_atPlace`). `adelicAut F a` acts at each place `j` by the local map induced by `a`
(`adelicAut_apply`, `atPlace_map`). At a place `j ≠ i`, the point `ofPlace F G i x` has
coordinate `1`, so its image also has coordinate `1` there. Hence `adelicAut F a (ofPlace F G i x)`
is the insertion of its own `i`-coordinate; this is the private lemma `adelicAut_ofPlace_eq` and
gives `adelicAut_ofPlace`. Applying it to `a` and to `a⁻¹` shows that the two local maps are
inverse to each other, since `adelicAut F a⁻¹` is the inverse of `adelicAut F a`. Both maps are
continuous as composites of `ofPlace F G i`, an adelic automorphism and `atPlace F G i`, and
multiplicative because all three maps are. For `atPlace_adelicAut`, the projection of
`adelicAut F a g` at `i` depends only on the `i`-coordinate of `g`, by the same place-wise
description, so it equals the projection of `adelicAut F a (ofPlace F G i (atPlace F G i g))`.

## Source

The adelic twist is the automorphism `θ` of Getz–Hahn, *An introduction to automorphic
representations* (2024), §18.5, printed pp. 486–488, in the Library's form
`adelicAut`. That an automorphism of `G` acts place by place on `G(𝔸_F)` is the definition of
the adelic points as a restricted product; the two lemmas spell this out for the Library's
`ofPlace` and `atPlace` and are not taken from the book.

## Dependencies

- `Langlands.TraceFormula.AdelicGroupAutomorphism`: `adelicAut`, `adelicAut_apply`.
- `Langlands.Global.AdelicLocalInclusion`: `ofPlace`, `atPlace_ofPlace_same`,
  `atPlace_ofPlace_of_ne`.
- `Langlands.Global.AdelicGroupLocalPoints` (imported through the former): `atPlace`,
  `ext_atPlace`, `atPlace_map`.

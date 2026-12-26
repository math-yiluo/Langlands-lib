# Reflections of the quotient torus for the endoscopic roots

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylReflection`, namespace
`Langlands.Stabilization.TwistedElliptic`.

For a torus `S` over `F`, an endomorphism `f` of the base-changed torus `geometric S` acts on
the geometric points `Geom S.toGrp` by `atGeom (CommGroupScheme.groupHom f)`.

## Evaluation of endomorphisms on geometric points (namespace `GeometricRoot`)

- `atGeom_mul`: the evaluation is multiplicative in the point.
- `atGeom_add`: the sum `f + g` of endomorphisms evaluates to the product of the values.
- `atGeom_comp`: composition `f ≫ g` evaluates to `g` after `f`.
- `atGeom_id`: the identity evaluates to the identity.

## Reflections

- `one_sub_comp_involutive`: if a character `χ` and a cocharacter `λ` satisfy `⟨χ, λ⟩ = 2`,
  then `λ ≫ χ = 2` and `(1 - χ ≫ λ)² = 1`.
- `reflection p hp : MulAut (Geom S.toGrp)` is the evaluation of `1 - χ ≫ λ`. It is its own
  inverse by the previous item.
- `reflection_apply`: `reflection p hp a = a / λ(χ(a))`, from `atGeom_add`.

## Endoscopic reflections (namespace `EndoscopicTorus`)

- `reflects_reflection`: `reflection p hp` satisfies `T.Reflects p`.
- `exists_reflects (hT : T.OrbitProperties) κ`: every pair in `T.endoPairs κ` has a
  reflection. An endoscopic pair is `a.endoPair` for an orbit root `a`, and
  `T.OrbitProperties` gives `⟨a.endoPair.1, a.endoPair.2⟩ = 2`. This is the first clause of
  `EndoscopicTorus.Comparison`.

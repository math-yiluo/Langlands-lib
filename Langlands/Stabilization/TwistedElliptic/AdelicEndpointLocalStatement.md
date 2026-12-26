# Local components of the endpoints of stable adelic cosets

`Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalStatement` is a proposition
definition (a `def` returning `Prop`). This module states it and does not prove it, and it
defines the local notions the statement uses.

## Setting

`F` is a number field, `G` a group scheme over `F` with `IsConnectedReductive G`, `θ : G ≅ G`
an automorphism and `p ∈ G(F)` (an element of `rationalPoints G`) with `IsQuasiSemisimple θ p`.
`stableι hG θ p` is the inclusion into `G` of the stable centralizer of `p θ`: the product of the
`θ`-fixed part of the centre with the identity component of the twisted centralizer (module
`Langlands.Stabilization.TwistedElliptic.StableCentralizer`). An `AdelicCoset (stableι hG θ p)`
is a point `c` of the fppf quotient of `G` by the stable centralizer over the adele ring `𝔸`,
given by its sheaf of local representatives `x`. `c.HasEndpoint θ p δ` says that every local
representative `x` of `c` satisfies `δ = x⁻¹ p θ(x)`, and `c.IsTranslate g c'` says that `x`
represents `c` exactly when `x g` represents `c'` (modules
`Langlands.Stabilization.TwistedElliptic.AdelicCosets` and `...AdelicAbelianization`).

Finite places are the elements `v` of `HeightOneSpectrum (𝓞 F)` with completion
`F_v = v.adicCompletion F`; real places are the `w : InfinitePlace F` with `w.IsReal`, with
completion `w.Completion`. Every completion has characteristic zero, being a field extension of
`F`.

## Definitions in `OrbitalSign`

- `finiteTwist θ v` and `realTwist θ w`: the automorphism `θ_v` of `G_{F_v}` obtained by
  extension of scalars along `F → F_v`.
- `finitePoint δ v` and `realPoint δ w`: the component `δ_v` of an adelic point
  `δ ∈ G(𝔸)`, read as a rational point of `G_{F_v}` through `baseChangeCoeffEquiv`.
- `IsLocallyQuasiSemisimple θ δ`: `IsQuasiSemisimple θ_v δ_v` holds at every finite place and at
  every real place.
- `FiniteNeutralIso hG θ δ ε v` and `RealNeutralIso hG θ δ ε w`: the neutral components
  `OrbitalSign.neutral θ_v δ_v` and `OrbitalSign.neutral θ_v ε_v` (identity components of the
  twisted centralizers) are isomorphic as group schemes over `F_v`.
- `NeutralBaseChange hG θ p`: at every finite and every real place `v`, the base change to `F_v`
  of the neutral component `OrbitalSign.neutral θ p hG` over `F` is isomorphic over `F_v` to the
  neutral component of the twisted centralizer of `p_v θ_v`, where `p_v` is the component of the
  diagonal adelic point `adelicPoint p`.

## The statement

For `F`, `G`, `θ` and `p` as above, writing `I` for the neutral component of the twisted
centralizer of `p θ`:

1. `IsLocallyQuasiSemisimple θ (adelicPoint p)` and `NeutralBaseChange hG θ p`: each `p_v θ_v`
   is quasi-semisimple and `I_{F_v}` is, up to isomorphism, the neutral component of its twisted
   centralizer.
2. For every adelic coset `c` of the stable centralizer and every endpoint `δ ∈ G(𝔸)` of `c`,
   `IsLocallyQuasiSemisimple θ δ` holds and the set of finite places `v` at which
   `FiniteNeutralIso hG θ δ (adelicPoint p) v` fails is finite.
3. If moreover `c.IsTranslate g c'` for some `g ∈ G(𝔸)` and `δ'` is an endpoint of `c'`, then
   `FiniteNeutralIso hG θ δ δ' v` holds at every finite place and `RealNeutralIso hG θ δ δ' w`
   at every real place.

The universe of `F` is the universe parameter `u` of the statement.

## Sources

These are the local properties of endpoints on which the definition of the orbital sign rests:
J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
§1.7, Definition 1.7.1, pp. 36–37 (the local sign of a quasi-semisimple twisted point, compared
across places), and J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst.
Math. Jussieu 3 (2004), §V.2, pp. 524–525, where the product of local signs is attached to the
endpoint `x⁻¹ p θ(x)` of an adelic transporter `x`. Labesse uses these properties without
stating them as separate results; this statement collects them.

## Why it is true

1. Quasi-semisimplicity is the existence of a stable Borel pair after extension to an algebraic
   closure, so it passes from `F` to `F_v`. The twisted centralizer is a fixed-point scheme,
   whose formation commutes with extension of scalars, and so does the identity component of a
   group of finite type over a field.
2. A coset `c` has a local representative `x` over a flat, surjective scheme `U` of finite
   presentation over `𝔸`. Above the point of `Spec 𝔸` given by the projection `𝔸 → F_v`, the
   scheme `U` has a point over a finite extension `L` of `F_v`, so `δ_v θ_v = x_L⁻¹ (p θ) x_L`
   over `L`. Quasi-semisimplicity is invariant under such conjugation. The class of `c` in
   `H¹(𝔸, I^+)`, for the stable centralizer `I^+`, lies in the restricted product of the local
   classes and is unramified at almost all `v`. Elements of `I^+` act on `I` by inner
   automorphisms, since the `θ`-fixed centre is central, so the neutral component at `δ_v` is an
   inner form of `I_{F_v}`, classified by an unramified class in `H¹(F_v, I_ad)`. By Lang's
   theorem and Hensel's lemma such a class is trivial whenever `I_ad` has a reductive model over
   the ring of integers of `F_v`, which holds for almost all `v`.
3. If `x` represents `c` then `x g` represents `c'`, so `δ' = g⁻¹ δ θ(g)`. At each place,
   conjugation by `g_v ∈ G(F_v)` maps the twisted centralizer of `δ'_v θ_v` isomorphically onto
   that of `δ_v θ_v` over `F_v`, and the isomorphism respects identity components.

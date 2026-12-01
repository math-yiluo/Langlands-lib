# Split charts whose only exceptional places are the two division places

Let `A` be a finite-dimensional algebra over a number field `F`, `D = Aˣ` its unit group
scheme, `G = GL_n`, and `p₁`, `p₂` finite places. A structure
`C : DivisionAlgebraAwayCharts A n p₁ p₂` consists of algebra isomorphisms
`C.finite p : F_p ⊗ A ≃ M_n(F_p)` for the finite places `p ≠ p₁, p₂` and
`C.infinite : F_∞ ⊗ A ≃ M_n(F_∞)`, and of subgroups `C.levels i` of the local points
`D(F_i)` forming a uniformly integral family, open and compact at the finite places,
containing almost all components of every adelic point, and equal to the preimage of
`GL_n(O_p)` under `C.finite p` outside a finite exceptional set containing `p₁` and `p₂`.

This module replaces the levels at the exceptional places other than `p₁`, `p₂` by the
preimages of the integral subgroups, so that the new exceptional set is `{p₁, p₂}`. Nothing in
the construction depends on `p₁ ≠ p₂`.

## Definitions and statements

`DivisionAlgebraAwayCharts.integralLevels C` is the family of subgroups equal to `C.levels` at
the archimedean places and at `p₁`, `p₂`, and to the preimage of
`integralSubgroup (Fin n) O_p` under `finiteAlgebraPlaceUnitEquiv F A p` followed by the
units map of `C.finite p` at every other finite place `p`.

- `integralLevels_finite`, `integralLevels_left`, `integralLevels_right` evaluate the family
  at the finite places.
- `mem_integralLevels_iff`: for `p ≠ p₁, p₂`, a point `x ∈ D(F_p)` lies in the new level if
  and only if its image under `finiteSplitPointEquiv A n p (C.finite p _ _)` lies in
  `glIntegralSubgroup F n p`.
- `integralLevels_eventuallyEq`: the new family agrees with `C.levels` at all but finitely
  many places.

`DivisionAlgebraAwayCharts.twoPlace C` is the structure with the same algebra isomorphisms as
`C`, levels `integralLevels C` and exceptional set `{p₁, p₂}`; the `simp` lemmas
`twoPlace_exceptional`, `twoPlace_finite`, `twoPlace_infinite` and `twoPlace_levels` record
these fields.

## Proofs

The membership criterion unfolds the comap and uses
`localGLEquiv_finiteSplitPointEquiv`, as `DivisionAlgebraAwayCharts.mem_level_iff` does. At a
finite place outside the exceptional set of `C` the new level is the old one by
`C.level_eq`, and the exceptional set is finite, which gives the cofinite agreement. The
fields of `twoPlace C` are then obtained as follows.

- Uniform integrality: `IsUniformlyIntegral.of_eventuallyEq` applied to `C.integral` and the
  cofinite agreement.
- Almost all components of an adelic point lie in the new levels: at the places outside the
  exceptional set of `C` where the component lies in `C.levels`.
- Open and compact: at `p₁` and `p₂` the level is that of `C`; at the other finite places it
  is the preimage of `glIntegralSubgroup F n p` under the topological group isomorphism
  `finiteSplitPointEquiv`, and `glIntegralSubgroup` is open and compact
  (`isOpen_glIntegralSubgroup`, `isCompact_glIntegralSubgroup`).
- The level equation outside `{p₁, p₂}` is `integralLevels_finite`.

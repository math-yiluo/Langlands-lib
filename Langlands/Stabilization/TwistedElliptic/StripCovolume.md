# Strip covolumes from a logarithmic chart

Module `Langlands.Stabilization.TwistedElliptic.StripCovolume`.

This module proves the measure-theoretic half of the connected Tamagawa
characterization stated in `Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa`.
For a connected reductive group `G` over a number field `F` and every real `t > 0`, exactly
one Haar measure `m` on the adelic points `G(𝔸_F)` satisfies `IsCovolume m t`. That
predicate (defined in `ConnectedTamagawa`) asks that `m` be a Haar measure, that `t > 0`, that the
character torsion be finite, that a character basis and a rational fundamental domain
exist, and that for every character basis `χ` and every fundamental domain `D` of the
rational points `G(F)`

```
#(X*(G)_tors) · (m(D ∩ logStrip χ)).toReal = t,
```

where `logStrip χ` is the set of adelic points whose character logarithms in the basis `χ`
lie in the unit box `[0,1)^n`. This is the normalization of the Tamagawa covolume through
the unit strip of the characters, as in J.-P. Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes*, Manuscripta Math. 104 (2001), §1.2 (pp. 409–411).
The chart sends the product of Lebesgue measure on the character coordinates
`Hom(X*(G), ℝ)` and Haar measure on `G(𝔸)¹` to a measure on `G(𝔸)`. The Haar
measure on `G(𝔸)¹` also induces a measure on the quotient `G(F)\G(𝔸)¹`.
This quotient measure has finite total mass for connected reductive `G`.

The arithmetic half of the characterization (finiteness
of `ker¹(F, G)`, existence of resolutions, finiteness and independence of the ambient
abelianized classes) is not treated here.

## Main declarations

- `StripChart F G` consists of a character basis `basis : Fin rank → X*(G)` (an `IsCharacterBasis`),
  together with a continuous map `lift : ℝ^rank → G(𝔸)` such that the character logarithm
  of `lift v` has coordinates `v` in the basis, and every `lift v` commutes with the rational
  points.
- `StripChart.chart` is the homeomorphism `ℝ^rank × G(𝔸)¹ ≃ G(𝔸)`, `(v, h) ↦ lift v · h`,
  where `G(𝔸)¹` is the norm-one subgroup (`normOneSubgroup F G`).
- `StripChart.chartMeasure ν` is the push-forward of `Lebesgue × ν` along the chart.
- `StripChart.exists_eq_chartMeasure` shows that every Haar measure on `G(𝔸)` is a positive multiple
  of the chart measure of the Haar measure of `G(𝔸)¹`.
- For σ-finite left-invariant `ν`, every character basis `χ` and every rational
  fundamental domain `D` of the chart measure, `StripChart.chartMeasure_strip` gives
  `chartMeasure ν (D ∩ logStrip χ) = ν(E)`, where `E` is the chosen fundamental
  domain of the rational norm-one points in `G(𝔸)¹`.
- `existsUnique_isCovolume_of_stripChart` proves that for an affine group locally
  of finite type with finite character
  torsion, a strip chart and a norm-one rational quotient of finite Haar mass, each `t > 0`
  is the strip covolume of exactly one Haar measure.
- `StripChart.exists_stripChart` and `StripChart.finite_characterTorsion` give a
  strip chart and finite character torsion for connected reductive groups.
- `connected_existsUnique_isCovolume` proves `∃! m, IsCovolume m t` for connected
  reductive `G` and `t > 0`.

All statements are universe-polymorphic in the number field `F : Type u`.

## Proof

**Coordinates.** For a character basis `χ` (bijectivity of
`(b, τ) ↦ Σ b_j χ_j + τ` on `ℤ^n × X*(G)_tors`), `coeff` and `torsionPart` invert the
bijection. Character logarithms vanish on torsion (`characterLog_torsion`), so the
logarithm of `g` evaluated on any character is determined by its values on the basis
(`characterLog_eq_sum`). Two character bases have the same rank (`rank_eq`), and their
change-of-basis matrices are mutually inverse integer matrices (`changeMatrix_mul`), so
their determinants are `±1` (`abs_det_changeMatrix`). Consequently the set of real vectors
whose coordinates in another basis lie in `[0,1)^n` has Lebesgue volume `1` (`volume_box`).

**The chart.** The coordinates map `coords g = (⟨log g, basis i⟩)_i` is a continuous
homomorphism to `ℝ^rank` with kernel the norm-one subgroup (`coords_normOne`,
`mem_normOne_of_coords_eq_zero`), and `lift` is a continuous section of it. Hence
`g ↦ (coords g, lift(coords g)⁻¹ g)` inverts `(v, h) ↦ lift v · h`, giving the
homeomorphism `chart`. Pushing `Lebesgue × ν` forward gives `chartMeasure ν`.
For s-finite `ν`, meaning a countable sum of finite measures, `chartMeasure_smul`
shows that scaling `ν` by a nonnegative real scales the chart measure by the same
factor. If `ν` is also left invariant, `chartMeasure_preimage` computes the mass
of the inverse image of a measurable rectangle in chart coordinates under left
translation. For σ-finite left-invariant `ν`, uniqueness of product measure on
rectangles then proves left invariance of `chartMeasure ν`
(`isMulLeftInvariant_chartMeasure`).

The norm-one subgroup is locally compact and second countable, hence σ-compact.
Its Haar measure is finite on compact sets, so it is σ-finite. In particular the
rectangle argument applies to this measure. The chart homeomorphism preserves
finiteness on compact sets. Testing the unit box times the whole norm-one group
shows that the chart measure is nonzero. Haar uniqueness gives `exists_eq_chartMeasure`.

**Strips.** For σ-finite left-invariant `ν`, a strip mass does not depend on the fundamental
domain (`IsFundamentalDomain.measure_set_eq`, using the `G(F)`-invariance of `logStrip χ`
from `logStrip_invariant`). Thus one can use the exact transversal `D₀` given by
`LeftCosetSpace.fundamentalDomain`. Because `lift v` commutes with the rational points,
each fibre `{h ∈ G(𝔸)¹ | lift v · h ∈ D₀}` is a fundamental domain of the rational norm-one
points. The equality of its `ν`-mass with `ν(E)` (`measure_fibre`) uses only left
invariance. Integrating over the coordinates
by Tonelli, the mass of `D ∩ logStrip χ` is `ν(E)` times the Lebesgue volume of the box in
the coordinates of `χ`, which is `1` (`chartMeasure_strip`). For the Haar measure of
`G(𝔸)¹`, `ν(E)` is the total mass `c₀` of the quotient Haar measure on `G(F)¹\G(𝔸)¹`
(`haar_normOneDomain`).

**Existence and uniqueness.** With `k = #(X*(G)_tors)`, finite total mass `c₀` (finite by
hypothesis, nonzero by `normOneRationalQuotientHaarMeasure_ne_zero`), the measure
`chartMeasure ((t / (k c₀)) · haar)` is a Haar measure whose strip masses are all
`t / k`, so it satisfies `IsCovolume m t`. A fundamental domain exists by
`LeftCosetSpace.isFundamentalDomain`. If `m'` also satisfies `IsCovolume m' t`, then
`m' = κ · m` for the Haar scalar factor `κ` (`Measure.isMulLeftInvariant_eq_smul`). A
fundamental domain for `m` is one for `m'`, and comparing the strip masses gives
`κ t = t`, hence `κ = 1`.

**Connected reductive groups.** By `rationalCharacterLattice` the character group is a
free `ℤ`-module of finite rank, so its torsion is trivial (`torsion_eq_zero`) and an
integral basis is a character basis (`isCharacterBasis_of_basis`). A split component
`A → G` (`exists_isSplitComponent`) gives, by the restriction of characters of finite index
(`characterRestrictionFiniteIndexStatement`) and its injectivity, the positive-real
logarithm section `PositiveRealTorus.logSection`. Composing it with the coordinate
functional of the integral basis gives the lift of a strip chart. Its values are images
of adelic points of the central torus `A`, so they commute with all adelic points
(`map_mul_comm_of_isCentral`). Finiteness of the norm-one quotient volume is
`connectedReductiveFiniteVolume`. Together these give
`connected_existsUnique_isCovolume`.

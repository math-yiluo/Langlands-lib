# The exterior factor of a restricted product test at two finite places

## The exterior factor

Let `G` be an affine group scheme over a number field `F` and `p₁`, `p₂` finite places. For a
finite set `S` of finite places, a function `fInf` on the archimedean points, local functions
`φ q` and subgroups `U q` of the local points, `awayTestFactor F G p₁ p₂ S fInf φ U` is the
function on the adelic points

`z ↦ fInf(z_∞) ∏_{q ∈ S, q ≠ p₁, p₂} φ q (z_q)` if `z_q ∈ U q` for all `q ∉ S`, and `0`
otherwise.

* `awayTestFactor_mul_inclusion`: for `p ∈ S` equal to `p₁` or `p₂`, the exterior factor is
  invariant under right multiplication by the adelic point with one nontrivial coordinate, at
  `p`. The coordinates at the other finite places are unchanged by the Library's
  `atPlace_mul_finitePlacePointInclusion_of_ne` (module
  `Langlands.TraceFormula.NormOneThreePlaceOrbital`), and the archimedean component is
  unchanged because the inserted point is trivial at every infinite place.
* `eq_mul_awayTestFactor`: if `f` satisfies `IsAdelicInfiniteFactorization F G S fInf φ U f`
  and `p₁ ≠ p₂` both lie in `S`, then
  `f(z) = φ p₁ (z_{p₁}) · φ p₂ (z_{p₂}) · awayTestFactor … z`.

## Comparison under the away isomorphism

Let `A` be a finite-dimensional `F`-algebra, `D` its unit group scheme, `G = GL_n`, and `C` a
`DivisionAlgebraAwayCharts A n p₁ p₂` with its away isomorphism `C.awayHomeomorph` between the
groups of adelic points of `D` and of `G` that are trivial at `p₁` and `p₂`. Let `S` contain
the exceptional set of `C`. Let `aInf` be a function on `GL_n(F_∞)`, `b p` functions on
`GL_n(F_p)`, and `φ' p` functions on the local points of `D` such that, for `p ∈ S` different
from `p₁`, `p₂`, `φ' p` is `b p` read through the chart `C.finite p` of the algebra at `p`.

`DivisionAlgebraAwayCharts.awayTestFactor_awayHomeomorph` proves: for every `y` in the away
group of `D`, the exterior factor on `D` built from `aInf` read through the infinite chart
`C.infinite`, the functions `φ'` and the subgroups `C.levels` takes at `y` the value of the
exterior factor on `G`, built from `aInf`, the functions `b` and the subgroups `GL_n(O_p)`, at
`C.awayHomeomorph y`.

Proof. The away isomorphism is given at every finite place `q ≠ p₁, p₂` by the chart
(`atPlace_awayHomeomorph_finite`, `localGLEquiv_awayHomeomorph_finite`) and at infinity by the
infinite chart (`infinite_awayHomeomorph`); outside the exceptional set the charts identify the
levels with `GL_n(O_q)` (`mem_level_iff`). Hence the integrality conditions, the archimedean
factors and the local factors correspond.

This comparison is derived in the Library from the charts; it is not quoted from a source. In
the global trace comparison of Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques*, 1984, §B.1.a (printed p. 78), the local components of the test
functions on `GL_n` and on the unit group agree outside the finite set of places where the
algebra ramifies. The statement above makes this agreement precise through the charts.

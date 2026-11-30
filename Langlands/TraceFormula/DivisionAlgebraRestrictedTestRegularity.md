# Regularity of restricted product tests on the units of a finite-dimensional algebra (proof)

The module proves the proposition
`Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularityStatement` of the module
`Langlands/TraceFormula/DivisionAlgebraRestrictedTestRegularityStatement`, as the theorem
`Langlands.TraceFormula.divisionAlgebraRestrictedTestRegularity`.

## The theorem

Let `E` be a number field, `A` a finite-dimensional `E`-algebra, and `Gₐ` the group scheme of
units `FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`. Write `E_∞` for
`InfiniteAdeleRing E`. Let `sInf : E_∞ ⊗[E] A ≃ₐ[E_∞] Matrix (Fin n) (Fin n) E_∞` be an
isomorphism of `E_∞`-algebras and let `U'` be a family of subgroups of the local points of
`Gₐ` that is uniformly integral, open and compact at every finite place, and contains the
component of every adelic point at almost every finite place. Let `S` be a finite set of
finite places, `fInf` a smooth compactly supported kernel on `GL_n(E_∞)`
(`ArchimedeanGL.SmoothCompactKernel E n`), and `φ' p` functions on the local points that are
locally constant with compact support for `p ∈ S`. If `f' : Gₐ(𝔸_E) → ℂ` satisfies

`f'(x) = fInf(Φ(x_∞)) ∏_{p ∈ S} φ' p (x_p)` when `x_p ∈ U' (.inr p)` for every finite place
`p ∉ S`, and `f'(x) = 0` otherwise

(`IsAdelicInfiniteFactorization`), where `Φ` is the matrix chart of the archimedean points
defined below, then `f'` is an adelic test function (`IsAdelicTestFunction E Gₐ f'`).

## Origin

The fact is the regularity of pure tensors of local test functions. For the points of an
integral model of a group `G` over a number field `F`, the space `C_c^∞(G(𝔸_F^∞))` is the
restricted tensor product of the spaces `C_c^∞(G(F_v))` with respect to the idempotents
`e_{K_v} = 1_{K_v} / meas(K_v)` of the subgroups `K_v = G(O_v)`, for chosen Haar measures:
Getz–Hahn, *An Introduction to Automorphic Representations*, §5.6, isomorphism (5.13) and
formula (5.14) (printed p. 151); where the measure gives `K_v` volume one, `e_{K_v}` is the
characteristic function of `K_v`. The product of such a function with a smooth compactly
supported function on `G(F_∞)` is a smooth compactly supported function on `G(𝔸_F)` in the
sense of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), §3.1, Example (printed p. 192): compactly supported, bi-invariant
under an open subgroup of `G(𝔸_f)` and smooth as a function of `G(F_∞)`; this is the class
that `IsAdelicTestFunction` formalizes. Neither text writes out a proof in the form used
here. The proof of this module is internal to the Library: the general statement
for an affine group scheme of finite type is the theorem
`AdelicGroupPoints.isAdelicTestFunction_restrictedProduct` of the module
`Langlands/Global/AdelicRestrictedProductTest`, and this module verifies its hypotheses on
the archimedean factor for the unit group of `A`, using the description of the topology of
the local points of the unit group in the module
`Langlands/GroupScheme/FiniteAlgebraLocalPointTopology`.

## Declarations

All declarations other than the main theorem are in the namespace
`Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularity`. In them `b` denotes the
basis `Module.finBasis E A` of `A` over `E`, with `d` elements.

- `infiniteChart E A n sInf : Gₐ(E_∞) → GL_n(E_∞)` is the matrix chart
  `Φ(x) = Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)`:
  the point `x` is sent to the unit of `E_∞ ⊗[E] A` it defines, and then to its image under
  `sInf`. This is the expression that appears in the statement, and it is definitionally
  equal to `FiniteAlgebraUnits.pointChart b E_∞ sInf x`.
- `infiniteChart_entry`: for `x : Gₐ(E_∞)` and indices `i`, `j`,
  `Φ(x)_{ij} = ∑_k x(c_k) · sInf(1 ⊗ b_k)_{ij}`,
  where `c_k = FiniteAlgebraUnits.coordinateFunction b k` is the `k`-th coordinate function
  on `Gₐ`, `x(c_k)` is its value at `x` (`affinePointEvaluation`), and `1 ⊗ b_k` is the `k`-th
  vector of the base-changed basis `b.baseChange E_∞`.
- `continuous_infiniteChart`: `Φ` is continuous.
- `hasCompactSupport_comp_infiniteChart`: if `f : GL_n(E_∞) → ℂ` has compact support, so has
  `f ∘ Φ`.
- `comp_infiniteChart_mem_plotSmooth`: if `f` is a smooth function on `GL_n(E_∞)`
  (`ArchimedeanGL.SmoothFunctions E n`), then `f ∘ Φ` is plot-smooth
  (`InfinitePlotSmoothFunctions E Gₐ`).

## Proofs

**Entries of the chart (`infiniteChart_entry`).** Let `u` be the unit of `E_∞ ⊗[E] A`
defined by `x`. Expanding `u` in the basis `b.baseChange E_∞` gives
`u = ∑_k r_k · (1 ⊗ b_k)` with `r_k` the `k`-th coordinate of `u`, and
`FiniteAlgebraUnits.repr_affinePointsEquiv` identifies `r_k` with `x(c_k)`. Since `sInf` is
`E_∞`-linear, `sInf(u) = ∑_k x(c_k) · sInf(1 ⊗ b_k)`, and one takes the `(i, j)` entry.

**Continuity and compact support.** `FiniteAlgebraUnits.continuous_pointChart` gives the
continuity of `Φ`. `FiniteAlgebraUnits.pointChartHomeomorph b E_∞ sInf` is a homeomorphism of
`Gₐ(E_∞)` onto `GL_n(E_∞)` with underlying map `Φ`, and composition with a homeomorphism
preserves compact support (`HasCompactSupport.comp_homeomorph`). The hypotheses of
`pointChartHomeomorph` on the coefficient ring `E_∞` and the target algebra are supplied by
instances: `E_∞` is a nontrivial, Hausdorff, locally compact, second countable topological
ring, and the matrix algebra over it, a finite product of copies of `E_∞`, carries the module
topology.

**Plot-smoothness (`comp_infiniteChart_mem_plotSmooth`).** Write
`c : E_∞ → mixedEmbedding.mixedSpace E` for the ring isomorphism
`InfiniteAdeleRing.ringEquiv_mixedSpace E` onto the real Banach algebra `ℝ^{r₁} × ℂ^{r₂}`.
Let `p : M → Gₐ(E_∞)` be a coordinate-smooth family on a manifold `M` modelled on a real
normed space: for every regular function `a` on `Gₐ`, the map `x ↦ c(p(x)(a))` is smooth. One
must show that `x ↦ f(Φ(p(x)))` is smooth.

Let `q(x) = archimedeanGLCoordinates E n (Φ(p(x)))`, a point of `GL_n` of the mixed space,
obtained by applying `c` to every matrix entry. The group `GL_n(ℝ^{r₁} × ℂ^{r₂})` is an open
subset of the Banach algebra of matrices, and its manifold structure is the one induced by
the inclusion (`Units.isOpenEmbedding_val`), so `q` is smooth as soon as the matrix-valued map
`x ↦ (q(x) : matrix)` is (`ContMDiff.of_comp_isOpenEmbedding`), and the latter is smooth as
soon as its entries are (the private lemma `contMDiff_matrix_of_entries`: the identification
of matrices with functions of two indices is a continuous linear map). By
`infiniteChart_entry` and the multiplicativity and additivity of `c`,

`q(x)_{ij} = ∑_k c(p(x)(c_k)) · c(sInf(1 ⊗ b_k)_{ij})`.

Each summand is the product of the smooth function `x ↦ c(p(x)(c_k))`, given by the
coordinate-smoothness of `p` applied to the regular function `c_k`, and of a constant, hence
smooth; a finite sum of smooth functions is smooth (`contMDiff_finsetSum`). So `q` is smooth.

By the definition of `ArchimedeanGL.smoothFunctions`, the function
`g ↦ f((archimedeanGLCoordinates E n).symm g)` is smooth on `GL_n` of the mixed space.
Composing it with `q` gives the smoothness of `x ↦ f(Φ(p(x)))`, because
`(archimedeanGLCoordinates E n).symm (q(x)) = Φ(p(x))`.

**The main theorem.** The hypothesis `IsAdelicInfiniteFactorization` says that `f'` is equal,
at every point, to the indicator function of the set
`{y | ∀ p ∉ S, y_p ∈ U' (.inr p)}` applied to `y ↦ fInf(Φ(y_∞)) ∏_{p ∈ S} φ' p (y_p)`; by
function extensionality `f'` is this function. The theorem
`AdelicGroupPoints.isAdelicTestFunction_restrictedProduct`, applied to `Gₐ` (an affine group
scheme locally of finite type over `E`), the family `U'`, the set `S`, the archimedean
function `φInf = fInf ∘ Φ` and the functions `φ'`, concludes that this function is an adelic
test function. Its hypotheses on `U'`, `S` and `φ'` are the hypotheses of the statement. Its
hypotheses on `φInf` hold by the preceding paragraphs: `φInf` is continuous, as the
composition of the continuous function `fInf` (`ArchimedeanGL.continuous`) with the
continuous chart `Φ`; it has compact support, because `fInf` has; and it is plot-smooth,
because `fInf` is smooth.

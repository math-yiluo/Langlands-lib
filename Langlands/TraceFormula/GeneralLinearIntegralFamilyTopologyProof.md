# Integral families of `GL_n` and `Res_{L/K} GL_n` on adelic points (proof)

`Langlands.TraceFormula.generalLinearIntegralFamilyTopology.{u}` proves
[`GeneralLinearIntegralFamilyTopologyStatement.{u}`](GeneralLinearIntegralFamilyTopologyStatement.md):
for a finite extension `L/K` of number fields and `n : ℕ`, with `GLₙ = GL_n` over `K` and
`Wₙ = Res_{L/K} GL_n`,

1. `IsUniformlyIntegral K Wₙ (localIntegralFamily K L n)`;
2. for every finite set `T` of places, the adelic points of `Wₙ` whose components outside `T`
   lie in `localIntegralFamily K L n`, and the adelic points of `GLₙ` whose components outside
   `T` lie in `glIntegralFamily K n`, form open sets.

The theorem is the conjunction of `isUniformlyIntegral_localIntegralFamily`,
`isOpen_weilIntegral` and `isOpen_glIntegral` below, all in the namespace
`Langlands.TraceFormula.GeneralLinearIntegralFamily`. The openness results are proved for an
arbitrary `T : Set (Place K)`, and applied to the finite set `T` of the statement. The
module has the same local `IsAffine` and `Smooth` instances for `GLₙ` and the same local
notations `GLₙ` and `Wₙ` as the statement module. It sets `maxRecDepth 4000` and
`synthInstance.maxHeartbeats 400000` for elaboration.

Notation: at a finite place `v` of `K`, `O_v = v.adicCompletionIntegers K`,
`E_v = K_v ⊗_K L`, `O_{E_v} = localIntegers K L v`, and
`GL_n(O_{E_v}) = localIntegralSubgroup K L n v` (pulled back to `Wₙ(K_v)` by
`localPointsEquiv`), as in `Langlands.TraceFormula.GeneralLinearBaseChangeLocal`.

## Inputs

From the Library:

- `Langlands.TraceFormula.GeneralLinearBaseChangeLocal`: `localPointsEquiv`, `localGLEquiv`,
  `localIntegers`, `localIntegralSubgroup`, `glIntegralSubgroup`, `localIntegralFamily`,
  `glIntegralFamily`, and the openness of the local subgroups `isOpen_localIntegralSubgroup`
  and `isOpen_glIntegralSubgroup`.
- `Langlands.GeneralLinearGroup.mem_integralSubgroup` (`Langlands.Group.GL.IntegralSubgroup`):
  a matrix lies in `GL_n` of a subring exactly when its entries and those of its inverse lie
  in the subring.
- The regular functions `GroupScheme.GeneralLinear.entrySection` and `inverseEntrySection` of
  `GLₙ` (`Langlands.GroupScheme.GeneralLinear`), whose values are the matrix entries and the
  inverse matrix entries (`affinePointsEquiv_entry_evaluation`,
  `affinePointsEquiv_inverseEntry_evaluation` in
  `Langlands.GroupScheme.GeneralLinearPointTopology`).
- `IsUniformlyIntegral` and `atPlace` (`Langlands.Global.AdelicGroupLocalPoints`), and
  `GroupScheme.affinePointEvaluation_map` (`Langlands.GroupScheme.AffinePointTopology`): values
  of regular functions commute with maps of points.

From the helper modules of this proof:

- `Langlands.Global.AdelicGroupCoordinateOpen`: `exists_regularFunction_of_natural`
  (a natural family of maps `G(A) → A` is evaluation of a regular function) and
  `AdelicGroupPoints.isOpen_forall_atPlace_mem` (local conditions that are open and, at almost
  every finite place, cut out by integrality of finitely many regular functions define an open
  set of adelic points).
- `Langlands.TraceFormula.GeneralLinearIntegralFamilyCoordinates`: `weilPointsEquiv`
  (`Wₙ(A) ≃* GL_n(A ⊗_K L)`, natural in `A`, equal to `localPointsEquiv` at completions),
  `basis_repr_map`, `exists_basis_integral`, `eventually_repr_mem_of_mem_localIntegers` and
  `eventually_mem_localIntegers_iff`.

## Openness for `GL_n`

`glCoordinate K n` is the family of `2n²` regular functions of `GLₙ`: `entrySection a c` and
`inverseEntrySection a c` for `a, c : Fin n`. `isOpen_glIntegral` applies
`isOpen_forall_atPlace_mem` with `U i = glIntegralFamily K n i`: at the infinite places
`U i` is the whole group, at a finite place it is open by `isOpen_glIntegralSubgroup`, and at
every finite place `v` a point lies in `GL_n(O_v)` exactly when the `2n²` functions take
values in `O_v`, by `mem_integralSubgroup` and the evaluation formulas of the entry sections.

## Openness for `Res_{L/K} GL_n`

Fix a `K`-basis `b` of `L`, indexed by a finite type `J`, made of algebraic integers
(`exists_basis_integral`).

- `weilCoordinateMap K L n b j A p`, for `j = (e, a, c, m)`, is the `m`-th coordinate in the
  `A`-basis `1 ⊗ b_m` of `A ⊗_K L` of the `(a, c)` entry of the matrix `weilPointsEquiv p`
  (`e = true`) or of its inverse (`e = false`).
- `weilCoordinateMap_natural`: these maps are natural in the `K`-algebra `A`, by
  `weilPointsEquiv_naturality`, `weilPointsEquiv_inv_naturality` and `basis_repr_map`.
- `exists_weilCoordinate`: so each of them is evaluation of a regular function of `Wₙ`
  (`exists_regularFunction_of_natural`), giving a finite family
  `a : Bool × Fin n × Fin n × J → Γ(Wₙ, ⊤)`.
- `isOpen_weilIntegral` applies `isOpen_forall_atPlace_mem` with `U i = localIntegralFamily
  K L n i` and these functions. The `U i` are open (the whole group at the infinite places,
  `isOpen_localIntegralSubgroup` at the finite places). At the almost all finite places `v` of
  `eventually_mem_localIntegers_iff`, an element of `E_v` lies in `O_{E_v}` exactly when its
  coordinates lie in `O_v`. Combined with `mem_integralSubgroup` and
  `weilPointsEquiv_placeCompletion`, a point of `Wₙ(K_v)` then lies in `GL_n(O_{E_v})` exactly
  when all the functions `a j` take values in `O_v`.

## Lifting points along jointly injective homomorphisms

Let `R` be a `K`-algebra and `π_x : R → B_x` a family of `K`-algebra homomorphisms, indexed by
`x : X`, that is jointly injective: `r = s` whenever `π_x r = π_x s` for all `x`.

- `eq_of_tensorMap_eq`: then the maps `π_x ⊗ id_L : R ⊗_K L → B_x ⊗_K L` are jointly injective,
  by comparing coordinates in the basis `1 ⊗ b_m` (`basis_repr_map`).
- `ofCoordinates b r` is the element `Σ_m r_m ⊗ b_m` of `R ⊗_K L` with coordinates `r`;
  `tensorMap_ofCoordinates` and `ofCoordinates_repr` compute its image under `π_x ⊗ id_L` and
  recover an element from its coordinates.
- `exists_matrix_lift`: given `g_x ∈ GL_n(B_x ⊗_K L)` and elements `r e a c m ∈ R` whose images
  under `π_x` are the coordinates of the `(a, c)` entries of `g_x` (`e = true`) and of `g_x⁻¹`
  (`e = false`), for all `x`, there is `M ∈ GL_n(R ⊗_K L)` whose entries map to those of every
  `g_x` under `π_x ⊗ id_L`. Proof: let `N_e` be the matrix with entries `ofCoordinates b
  (r e a c)`. Its image under `π_x ⊗ id_L` is `g_x` or `g_x⁻¹`. The products `N_true N_false`
  and `N_false N_true` have image `1` under every `π_x ⊗ id_L`, hence are `1` by joint
  injectivity, so `M = (N_true, N_false)` is a unit.
- `exists_point_lift`: the same for points. Given `K`-algebras `A_x`, points `g_x ∈ Wₙ(A_x)`
  and elements of `R` mapping to the coordinates of the entries of `weilPointsEquiv g_x` and
  of its inverse, there is `Q ∈ Wₙ(R)` with `Wₙ.affinePointMap π_x Q = g_x` for every `x`:
  take `Q = weilPointsEquiv⁻¹ M` and use `weilPointsEquiv_naturality`.

## Uniform integrality

- `IntegralIndex K L n` is the type of pairs `(v, k)` of a finite place `v` of `K` and an
  element `k ∈ GL_n(O_{E_v})`.
- `uniformSubalgebra K L n` is the `K`-subalgebra of `∏_{(v, k)} K_v` of the families `f` such
  that, for all but finitely many finite places `v`, `f_{(v, k)} ∈ O_v` for every
  `k ∈ GL_n(O_{E_v})`. It is closed under sums and products since the union of two finite sets
  is finite, and contains `K` since an element of `K` is integral at almost every place (it
  is a finite adele).
- `uniformEval K L n x` is the evaluation `uniformSubalgebra → K_v` at `x = (v, k)`, a
  `K`-algebra homomorphism, and `uniformEvalHom` is the same as a morphism of `CommAlgCat`.
  These evaluations are jointly injective (two families with the same components are equal).
- `uniformCoordinate K L n b e a c m` is the family whose `(v, k)` component is the `m`-th
  coordinate of the `(a, c)` entry of `k` (`e = true`) or of `k⁻¹` (`e = false`), as matrices
  over `E_v` by `weilPointsEquiv`. It lies in `uniformSubalgebra`: at the almost all `v` of
  `eventually_repr_mem_of_mem_localIntegers`, the entries of `k` and `k⁻¹` lie in `O_{E_v}`
  (`mem_integralSubgroup`), so their coordinates lie in `O_v`. By definition
  (`uniformEval_uniformCoordinate`) its value at `(v, k)` is that coordinate.
- `exists_uniformPoint`: there is `Q ∈ Wₙ(uniformSubalgebra)` whose image under the evaluation
  at every `(v, k)` is `k`. This is `exists_point_lift` with `R = uniformSubalgebra`, the
  evaluations `uniformEval`, `g_{(v, k)} = k` and the families `uniformCoordinate`.
- `isUniformlyIntegral_localIntegralFamily`: let `a` be a regular function of `Wₙ` and `Q` as
  above. The value `a(Q)` is an element of `uniformSubalgebra`, so for all but finitely many
  finite places `v`, its components `a(Q)_{(v, k)}` lie in `O_v` for every
  `k ∈ GL_n(O_{E_v})`. Since the image of `Q` at `(v, k)` is `k` and values of regular
  functions commute with maps of points (`affinePointEvaluation_map`),
  `a(Q)_{(v, k)} = a(k)`. So `a(k) ∈ O_v` for every `k ∈ GL_n(O_{E_v})` at almost every `v`.

## Sources and route

The statement is derived from Getz–Hahn, *An Introduction to Automorphic Representations*
(2024), §2.3, Proposition 2.3.1 (printed p. 57), registered source
`getz-hahn-2024-automorphic-representations`; the statement's Markdown records the derivation.
The proof here is internal to the Library and differs from the argument sketched in the
statement's Markdown in part 1: instead of describing the coordinate ring of `Wₙ` by
generators, it evaluates a regular function at the single point `Q` over the algebra of
uniformly integral families, so no description of the coordinate ring is needed. Part 2
follows the sketched argument, with the generators replaced by the coordinate functions of
`exists_weilCoordinate` and `glCoordinate`.

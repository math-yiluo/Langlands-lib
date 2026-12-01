# Local centralizer isomorphisms for corresponding rational points

Let `F` be a number field, `A` a central division algebra over `F`, `D` its unit group scheme,
`G = GL_n`, and `p` a finite place with completion `K = F_p`. Let `Δ` be a central division
algebra over `K` with its module topology and `t : K ⊗_F A ≃ Δ` an isomorphism of
`K`-algebras. The groups `GL_n(K)` and `Δˣ` carry their Borel σ-algebras.

* `finiteMatrixChart p : G(F_p) ≃ₜ* GL_n(K)` is the Library's identification
  `localGLHomeomorph F n (.inr p)` of the local points of `G` with invertible matrices;
  `finiteMatrixChart_rational` says that the local matrix of a rational point `z` is the image
  of its matrix under `F → K`.
* `placeChart_rational`: under the chart `FiniteAlgebraUnits.PlaceChart.placeChart A p t :
  D(F_p) ≃ₜ* Δˣ`, the local component of a rational point `z'` of `D` is the unit with value
  `t(1 ⊗ z')`.
* `exists_localCentralizerIso`. Let `r` be a rational point of `G` and `r'` a rational point of
  `D` that correspond (`Corresponds F A`), with local components `γ ∈ GL_n(K)` and `γ' ∈ Δˣ` in
  the two charts, and let `m`, `m'` be measures on `GL_n(K)` and `Δˣ`. Then there is an
  isomorphism of topological groups `Ψ` from the centralizer of `γ` onto the centralizer of
  `γ'` such that
  1. for all rational points `z` of `G` and `z'` of `D` with `z = P(r)` and `z' = P(r')` for a
     polynomial `P ∈ F[X]`, `Ψ` sends the local component of `z` (when it centralizes `γ`) to
     the local component of `z'`;
  2. for all functions `f` on `GL_n(K)` and `f'` on `Δˣ` with `AreMatching m m' f f'`, the
     functions match at `γ`, `γ'` through `Ψ` (`OrbitalMatchingVia`).

Proof. By `corresponds_of_divisionChart`, `γ` and `γ'` correspond over `K`; take
`Ψ = Corresponds.centralizerEquiv`. Property 1 is
`Corresponds.centralizerEquiv_apply_rational_aeval`. Property 2: `AreMatching` gives `MatchAt`
at the corresponding pair, `Ψ` sends `γ` to `γ'` (`Corresponds.centralizerEquiv_apply_self`),
and `MatchAt.orbitalMatchingVia` applies.

This is derived in the Library; it is not quoted from a source. It is the local input, at the
places where the algebra remains a division algebra, of the comparison of global orbital
integrals at corresponding rational elements. The local matching it uses is that of
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, 1984,
§B.2.a (printed p. 83). The global comparison is the geometric input of their §B.1.a (printed
p. 78).

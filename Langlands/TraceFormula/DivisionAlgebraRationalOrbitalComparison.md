# Orbital integrals at corresponding rational points of `GL_n` and a division algebra

Let `F` be a number field, `A` a central division algebra over `F`, `D` its unit group scheme
and `G = GL_n` with `n > 0`, both connected reductive. Let `p₁ ≠ p₂` be finite places at which
`A` remains a division algebra: `Δᵢ` is a central division algebra over `F_{pᵢ}` with its
module topology and `tᵢ : F_{pᵢ} ⊗_F A ≃ Δᵢ` an isomorphism of `F_{pᵢ}`-algebras. Let `C` be a
`DivisionAlgebraAwayCharts A n p₁ p₂` (charts of `A` at all other places), `q_D`, `q_G`
canonical norm-one projections, and `m₁, m₂, m₁', m₂'` Haar measures on `GL_n(F_{p₁})`,
`GL_n(F_{p₂})`, `Δ₁ˣ`, `Δ₂ˣ` (Borel σ-algebras). Assume that the quotient of the norm-one adelic
group of `D` by its rational points is compact.

Write `DG` for the decomposition of the norm-one adelic group of `G` into
`GL_n(F_{p₁}) × GL_n(F_{p₂})` and its norm-one away group
(`chartedNormOneDecomposition` with the charts `finiteMatrixChart`), `DD` for the
decomposition of the norm-one adelic group of `D` into `Δ₁ˣ × Δ₂ˣ` and its norm-one away group
(charts `placeChart A pᵢ tᵢ`), and `Φ₁ = C.normOneAwayHomeomorph` for the isomorphism of the
two norm-one away groups.

`exists_divisionRationalOrbitalScale` proves that there is a constant `κ > 0`, depending only
on these data, such that for all rational points `r` of `G` and `r'` of `D` that correspond
(`Corresponds F A`), all functions `fᵢ` on `GL_n(F_{pᵢ})` and `fᵢ'` on `Δᵢˣ` with
`AreMatching mᵢ mᵢ' fᵢ fᵢ'`, every function `W'` on the norm-one away group of `D`, all right
invariant measures on the centralizers of `δ = rationalNormOne r` and `δ' = rationalNormOne r'`
that are finite on compact sets and positive on open sets, all quotient measures `ν`, `ν'`
compatible with them and the Haar measures of the norm-one groups, and all quotient measures
`νR`, `νR'` of the two centralizers by their rational points, compatible with the counting
measures and of equal total mass,

`orbitalIntegral δ ν (y ↦ f₁(y₁) f₂(y₂) W'(Φ₁⁻¹ y_A)) =
  orbitalIntegral δ' ν' (y ↦ κ · f₁'(y₁) f₂'(y₂) W'(y_A))`,

where `(y₁, y₂, y_A)` are the coordinates in `DG`, respectively `DD`.

The constant is returned with the measures that define it: there are Haar measures `μ_J` on the
norm-one away group of `G` and `μ_J'` on that of `D` such that the Haar measure of the norm-one
group of `G` (`Measure.haar`) is the image of `(m₁ × m₂) × μ_J` under `DG`, that of `D` is the
image of `(m₁' × m₂') × μ_J'` under `DD`, and the image of `μ_J` under `Φ₁⁻¹` is `κ • μ_J'`.

## Proof

Apply `exists_rationalOrbitalScale` to the four local groups (it supplies `κ` with the
measures `μ_J`, `μ_J'` and their identities); they are locally compact,
Hausdorff and second countable (for the units of `Δ₁`, `Δ₂` second countability is
`DivisionWeylTorus.units_secondCountableTopology`, module
`Langlands.JacquetLanglands.DivisionWeylMeasure`), and their Haar measures are right
invariant
(`generalLinear_haar_rightInvariant`, `divisionUnits_haar_rightInvariant`). For corresponding
`r`, `r'`, `exists_localCentralizerIso` at `p₁` and `p₂` gives the isomorphisms of the local
centralizers, their compatibility with the rational centralizers, and the matching of the
local functions through them. The centralizer of `δ` is commutative
(`centralizer_commutative_of_isRegularSemisimple`). The total mass of `νR'` is finite because
the quotient of the centralizer of `δ'` by its rational points is compact
(`measure_univ_ne_top_of_cocompact_centralizer`), and `νR` has the same mass.

## Origin

The theorem is derived in the Library; it is not quoted from a source. It is the equality, up
to a constant depending only on the measures, of the global orbital integrals of factorizable
functions with matching local components at corresponding rational elements of `GL_n` and of a
division algebra. This comparison is the geometric input of the global trace comparison of
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, 1984,
§B.1.a (printed p. 78). There the global orbital integrals of factorizable functions factor
into local orbital integrals (§A.1.c, printed p. 44; Getz–Hahn, *An Introduction to Automorphic
Representations*, 2024, Lemma 17.8.3, printed pp. 463–464), and the local functions match in
the sense of §B.2.a (printed p. 83). Deligne–Kazhdan–Vignéras choose compatible Haar measures
on the two groups and their centralizers, so their identity has no constant. Here the measures
are normalized independently, and the constant is their ratio.

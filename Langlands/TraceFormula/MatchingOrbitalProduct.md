# Matching of orbital integrals through product decompositions

All orbital integrals are for the trivial twist, and all left quotients carry their Borel
σ-algebras. Write `Z(δ)` for the centralizer `twistedCentralizer (MonoidHom.id G) δ`.

## The relation

Let `G` and `G'` be topological groups with Borel σ-algebras, `δ ∈ G`, `δ' ∈ G'`, and let
`Ψ : Z(δ) ≃ Z(δ')` be an isomorphism of topological groups. For measures `μ` on `G` and `μ'`
on `G'` and functions `f : G → ℂ`, `f' : G' → ℂ`, the proposition
`OrbitalMatchingVia δ δ' Ψ μ μ' f f'` says: for every right invariant Haar measure `μC` on
`Z(δ)`, every right invariant measure `μC'` on `Z(δ')` with `Ψ_* μC = μC'`, and all quotient
measures `ν`, `ν'` with `IsCompatible Z(δ) μ μC ν` and `IsCompatible Z(δ') μ' μC' ν'`, the
orbital integrals `orbitalIntegral δ ν f` and `orbitalIntegral δ' ν' f'` are equal.

This is the form of matching in which the measures on the two centralizers are identified by
one fixed isomorphism. The matching of orbital integrals on `GL_n` and on the unit group of a
division algebra is that of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales
simples p-adiques*, 1984, §B.2.a (printed p. 83). There the measures on the centralizers of
corresponding elements are transported along the identification of the centralizers (Badulescu,
*Correspondance de Jacquet–Langlands pour les corps locaux de caractéristique non nulle*, 2002,
§6, printed p. 746). The definition and the three results below are internal and derived in the
Library. They are stated for abstract groups and isolate the measure-theoretic part of the
comparison of orbital integrals, locally and for the global orbital integrals of factorizable
functions (§A.1.c, printed p. 44).

## Results

* `orbitalMatchingVia_of_equiv`. Let `G'` be locally compact Hausdorff, `ψ : G ≃ G'` an
  isomorphism of topological groups with `ψ δ = δ'`, and `ψ_* μ = c • μ'` with `c : ℝ≥0`.
  Then for every `f' : G' → ℂ` the functions `f' ∘ ψ` and `c · f'` match at `δ` and `δ'`
  through the restriction `centralizerContinuousMulEquiv ψ hδ : Z(δ) ≃ Z(δ')` of `ψ`. Its
  membership test is the Library's `Langlands.BaseChange.map_mem_twistedCentralizer_iff` at the
  identity twists, and for `δ' = ψ δ` it is `Langlands.BaseChange.twistedCentralizerEquiv`
  at the identity twists. The proof first substitutes `δ' = ψ δ`. It then transports a
  compatible quotient measure by `Langlands.BaseChange.isCompatible_map_twistedOrbit` and
  compares it with the given one by `IsCompatible.smul_eq_smul`, which yields the scalar `c`.
  Next it changes variables in the orbital integral by
  `Langlands.BaseChange.integrable_and_twistedOrbitalIntegral_map_equiv`. Finally the two
  scalings come from the Library: `twistedOrbitalIntegral_smul_measure` moves the factor `c`
  of the quotient measure out of the integral, and
  `Langlands.BaseChange.twistedOrbitalIntegral_const_smul` at the identity twist moves it
  back into the function, with `Complex.real_smul` identifying the two scalar actions.

* `OrbitalMatchingVia.of_conj`. Let `μ` be left invariant and `x ∈ G`. If `f` and `f'` match
  at `x⁻¹ δ x` and `δ'` through `Ψ`, then they match at `δ` and `δ'` through the composition
  of the conjugation `twistedCentralizerConj : Z(δ) ≃ Z(x⁻¹ δ x)`, `g ↦ x⁻¹ g x`, with `Ψ`.
  The proof transports the centralizer and quotient measures by
  `isCompatible_twistedQuotientConj` and uses `twistedOrbitalIntegral_twistedQuotientConj`.

* `OrbitalMatchingVia.prod`. Let `D : G₁ × G₂ ≃ G` and `D' : G₁' × G₂' ≃ G'` be isomorphisms
  of topological groups, all six groups being locally compact, Hausdorff and second countable,
  and let `μᵢ`, `μᵢ'` be right invariant Haar measures on the factors. Let `Ψᵢ` be isomorphisms
  between the centralizers of the `i`-th components of `δ` and `δ'`, and assume the two
  component centralizers of `δ` are commutative. If `fᵢ` and `fᵢ'` match through `Ψᵢ` for
  `i = 1, 2`, then `x ↦ f₁(x₁) f₂(x₂)` and `x ↦ f₁'(x₁) f₂'(x₂)` match at `δ` and `δ'`, for the
  images of the product measures under `D` and `D'`, through
  `productCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂`. This isomorphism `Z(δ) ≃ Z(δ')` is the product
  `Ψ₁ × Ψ₂` conjugated by the identifications `twistedCentralizerProductEquiv` of `Z(δ)` and
  `Z(δ')` with the products of the component centralizers; `productCentralizerEquiv_apply`
  gives its value `D' (Ψ₁ c₁, Ψ₂ c₂)` at `c = D (c₁, c₂)`.

  Proof. Choose Haar measures on the two component centralizers of `δ`; they are right
  invariant by commutativity. By uniqueness of right Haar measure
  (`exists_eq_smul_of_isMulRightInvariant`) the given measure on `Z(δ)` is a scalar multiple
  of their product, and the scalar is moved into the first factor. Compatible quotient
  measures for the factors exist (`compatibleMeasureExists`); by `twistedOrbitalProduct` their
  product is compatible with the product measures and the orbital integral of the tensor
  product is the product of the factor orbital integrals; by `IsCompatible.unique` the product
  quotient measure is the given one. On the other side take the images of the factor measures
  under `Ψ₁`, `Ψ₂`. Their product is the image of the product under the assembled isomorphism
  (`map_productCentralizerEquiv`, from `Measure.map_prod_map`), hence equals the given measure
  on `Z(δ')`, and the same factorization holds. The two factor matchings conclude.

* `OrbitalMatchingVia.prod₃`. The same statement for decompositions
  `D : (L₁ × L₂) × J ≃ G` and `D' : (L₁' × L₂') × J' ≃ G'` into three factors, with three
  matchings through `Ψ₁`, `Ψ₂`, `Ψ₃` and commutative component centralizers of `δ`: the
  functions `x ↦ f₁(x₁) f₂(x₂) f₃(x₃)` and `x ↦ f₁'(x₁) f₂'(x₂) f₃'(x₃)` match through
  `tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃`, whose value at `c = D ((c₁, c₂), c₃)` is
  `D' ((Ψ₁ c₁, Ψ₂ c₂), Ψ₃ c₃)` (`tripleCentralizerEquiv_apply`). It is obtained by applying
  `OrbitalMatchingVia.prod` to the identity decomposition of `L₁ × L₂` and then to `D`.

* `OrbitalMatchingVia.orbitalIntegral_eq_of_covolume`. Let `G'` be locally compact, Hausdorff
  and second countable, and let `f`, `f'` match at `δ`, `δ'` through `Ψ`, with `Z(δ)`
  commutative. Let `Γ ≤ G` and a discrete `Γ' ≤ G'` be subgroups such that `Ψ` maps
  `Γ ∩ Z(δ)` onto `Γ' ∩ Z(δ')`. Then for all right invariant measures `μC`, `μC'` on the two
  centralizers that are finite on compact sets and positive on nonempty open sets, all
  quotient measures `ν`, `ν'` compatible with `(μ, μC)` and `(μ', μC')`, and all quotient
  measures `νR`, `νR'` on `(Γ ∩ Z(δ)) \ Z(δ)` and `(Γ' ∩ Z(δ')) \ Z(δ')` compatible with
  `(μC, counting measure)` and `(μC', counting measure)` that have the same finite total mass,
  the orbital integrals of `f` at `δ` and of `f'` at `δ'` are equal. The proof applies
  `map_eq_of_equal_count_covolumes` to obtain `Ψ_* μC = μC'` and then the matching.

The auxiliary lemma `isMulLeftInvariant_of_mul_comm` shows that a right invariant measure on
a commutative group is left invariant. The converse passage from left to right invariance is
the Library's `Langlands.TraceFormula.isMulRightInvariant_of_forall_mul_comm` (module
`Langlands.TraceFormula.GeneralLinearBaseChangeLocalMatching`). The product `Ψ₁ × Ψ₂`
of the two isomorphisms of topological groups is the Library's
`Langlands.JacquetLanglands.continuousMulEquivProdCongr` (module
`Langlands.JacquetLanglands.HarrisAwaySplitting`).

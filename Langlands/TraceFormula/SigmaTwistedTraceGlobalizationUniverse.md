# Independent field universes in the σ-stable twisted trace globalization

## Statement

`SigmaTwistedTraceGlobalizationUniverseReductionStatement.{uF, uE, uR, uW}` is the implication

`SigmaTwistedTraceGlobalizationStatement.{uF, uF, uR, uW}` →
`SigmaTwistedTraceGlobalizationStatement.{uF, uE, uR, uW}`.

The globalization of a nonzero local twisted trace to a σ-stable cuspidal representation, for
a cyclic extension `E/F` with `E` in the universe of `F`, implies the same globalization for
an extension `E` in an arbitrary universe `uE`. The universe `uR` of the given local
representation and the universe `uW` of the local spaces of the produced presentation are the
same on both sides. `sigmaTwistedTraceGlobalization_of_sameUniverse` proves the implication.

## General local transport

`exists_twistedDistribution_eq_of_algEquiv`. Let `F` be a field, `R` and `S` commutative
topological `F`-algebras, `σ` and `σ'` automorphisms of `R` and `S`, and `e : R ≃ S` an
`F`-algebra isomorphism that is a homeomorphism with `e ∘ σ = σ' ∘ e`. Let
`κ : GL_n(R) ≃ GL_n(S)` be the induced isomorphism (`generalLinearRingEquiv`). Suppose that
`GL_n(R)` and `GL_n(S)` are Hausdorff, locally compact and totally disconnected, with Borel
σ-algebras. Let `τ'` be an admissible representation of `GL_n(S)` with an isomorphism
`A' : τ' ≅ τ'^{σ'}` (`SigmaIntertwiner`), and let `τ` be a representation of `GL_n(R)`
equivalent to `τ' ∘ κ`. Let `μ` be a Haar measure on `GL_n(R)` and `μ'` its image under `κ`,
and let `φ`, `φ'` be Schwartz–Bruhat functions with `φ' ∘ κ = φ`. Then `τ` is admissible and
has an isomorphism `A : τ ≅ τ^σ` with `tr (τ(φ) ∘ A) = tr (τ'(φ') ∘ A')`.

Proof. Admissibility passes to `τ' ∘ κ` (`isAdmissible_comp_continuousMulEquiv`) and then to
`τ` (`isAdmissible_iff_of_equiv`). `SigmaIntertwiner.pullbackRingEquiv` pulls `A'` back to an
intertwiner of `τ' ∘ κ`, and `SigmaIntertwiner.transport` moves it to `τ`. The twisted trace
is invariant under equivalence (`twistedDistribution_eq_of_equivalent`) and under the change
of group (`twistedDistribution_comp_equiv`), once `φ'` is written as the pullback of `φ` along
`κ⁻¹`.

`exists_twistedDistribution_ne_zero_of_equiv_comp`. In the same setting, let `ρ` and `ρ'` be
representations of monoids `H₁` and `H₂`, `c : H₂ → H₁` a monoid homomorphism with
`ρ' ≅ ρ ∘ c`, and `ψ : GL_n(R) → H₁`, `ψ' : GL_n(S) → H₂` homomorphisms with
`c ∘ ψ' ∘ κ = ψ`. If `ρ' ∘ ψ'` is admissible with an isomorphism `A'` onto its
`σ'`-conjugate and `tr ((ρ' ∘ ψ')(φ') ∘ A') ≠ 0`, then `ρ ∘ ψ` is admissible and has an
isomorphism `A` onto its `σ`-conjugate with `tr ((ρ ∘ ψ)(φ) ∘ A) ≠ 0`. The proof builds the
equivalence `ρ ∘ ψ ≅ (ρ' ∘ ψ') ∘ κ` from the inverse of `ρ' ≅ ρ ∘ c` and applies the previous
result.

## Splitting lemmas

For an `F`-algebra isomorphism `e : E ≃ E'`, an automorphism `σ` of `E` and an `F`-algebra `A`,
`tensorCongr_autCongr_apply` says that `id ⊗ e : A ⊗_F E → A ⊗_F E'` carries `id ⊗ σ` to
`id ⊗ (e σ e⁻¹)`. `tensorCongr_symm_tensorCongr_apply` says that `id ⊗ e⁻¹` inverts `id ⊗ e`,
and `tensorCongr_symm_autCongr_apply` is the intertwining property for the inverse.
`isCyclicShiftSplit_of_algEquiv` deduces that `IsCyclicShiftSplit F E A σ l` implies
`IsCyclicShiftSplit F E' A (e σ e⁻¹) l`: composing the splitting `A ⊗_F E ≃ A^l` with
`(id ⊗ e)⁻¹` gives a splitting of `A ⊗_F E'` on which `e σ e⁻¹` acts as the cyclic shift.

## Proof of the reduction

Let `E/F` and the data of `SigmaTwistedTraceGlobalizationStatement` be given, with `E` in the
universe `uE`.

1. `HeckeCharacter.exists_algEquiv_baseUniverse` gives a field `E'` in the universe of `F`
   and an `F`-algebra isomorphism `e : E ≃ E'`. `E'` is a number field
   (`NumberField.of_ringEquiv`) with compact adele quotient (`adeleQuotientCompact`). The
   automorphism `σ' = e σ e⁻¹` makes `E'/F` cyclic of degree `l`: finiteness and the degree
   pass along `e`, the order of `σ'` equals that of `σ`, and an element of `E'` fixed by `σ'`
   is `e` of an element of `E` fixed by `σ`, hence comes from `F`.
2. The place `q = finitePlaceEquiv e⁻¹ w` of `E'` lies above `v`
   (`HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv`), and it is the only one, since
   `finitePlaceEquiv e` carries places of `E'` above `v` to places of `E` above `v` and `w` is
   the only such place. `isCyclicShiftSplit_of_algEquiv` transports the splitting conditions at
   the infinite places and at `v₁`, `v₂`, `v₃`.
3. Give `F_v ⊗_F E` and `F_v ⊗_F E'` their module topologies over `F_v`. The isomorphism
   `ε = id ⊗ e : F_v ⊗_F E ≃ F_v ⊗_F E'` is a homeomorphism
   (`IsModuleTopology.continuous_of_linearMap`), and it carries `σv = id ⊗ σ` to
   `σv' = id ⊗ σ'`. Let `κ : GL_{r+1}(F_v ⊗_F E) ≃ GL_{r+1}(F_v ⊗_F E')` be the induced
   isomorphism. Over `E'` take the Haar measure `μ' = κ_* μ`, the test function `φ' = φ ∘ κ⁻¹`
   and the representation `τ' = τ ∘ κ⁻¹` on the same space. `exists_twistedDistribution_eq_of_algEquiv`,
   applied to `ε⁻¹`, makes `τ'` admissible with an intertwiner `A'` and
   `tr (τ'(φ') ∘ A') = tr (τ(φ) ∘ A) ≠ 0`. `τ'` is irreducible
   (`isIrreducible_comp_continuousMulEquiv_iff`).
4. The globalization over `E'` gives a cuspidal operator realization `T'` of `GL_{r+1}` over
   `E'` and a spectral presentation `P'`, with unitary central character, `σ'`-stable class,
   supercuspidal components above `v₁` and `v₂`, irreducible admissible component at `q`, and a
   nonzero twisted trace of that component read on `GL_{r+1}(F_v ⊗_F E')` at `μ'` and `φ'`.
5. Arithmetic pullback along `e` gives the realization `T = T'.arithmeticComap e` over `E` and
   the presentation `P = P'.arithmeticComap e`.
   * `arithmeticComapUnitaryCentralCharacter` gives the unitary central character.
   * `T` is an arithmetic transport of `T'` along `e`
     (`CuspidalOperatorRealization.isArithmeticTransport_arithmeticComap`). Composing this
     transport, the `σ'`-stability of `T'` and the inverse transport gives the transport of the
     class of `T` to itself along `e⁻¹ σ' e = σ`, which is its `σ`-stability.
   * `arithmeticComap_localComponent_isSupercuspidal_iff` carries supercuspidality from the
     place `finitePlaceEquiv e⁻¹ z` of `E'` to each place `z` of `E` above `v₁` and `v₂`.
   * `arithmeticComapLocalComponentEquiv` identifies the component of `P'` at `q` with the
     component of `P` at `w` read through the completion isomorphism `localEquiv e⁻¹ w`.
     Irreducibility and admissibility pass along it.
6. `finiteTensorMap_congr_apply` shows that the completion isomorphism composed with the
   `q`-component of `finiteTensorMap v` and with `κ` equals the `w`-component of
   `finiteTensorMap v`. `exists_twistedDistribution_ne_zero_of_equiv_comp`, applied to `ε`,
   carries the nonzero twisted trace of step 4 to a nonzero twisted trace
   `tr (Π_w(φ) ∘ A'') ≠ 0` at `μ` and `φ`, for the component `Π_w` of `P` read on
   `GL_{r+1}(F_v ⊗_F E)`.

## Origin

This is internal bookkeeping with no counterpart in the literature: it removes the universe
restriction on the extension field in `SigmaTwistedTraceGlobalizationStatement`, whose
mathematical content comes from Henniart–Lemaire 2011, II.6.16, and Arthur–Clozel 1989,
Chapter 1, §6.3. The argument follows `cyclicStableCuspidalSpectralComparison_of_sameUniverse`
and `cyclicBaseChangeEllipticTraceIdentity_of_sameUniverse`. Here the local twisted trace is
moved to the new field before the globalization and back to `E` after it.

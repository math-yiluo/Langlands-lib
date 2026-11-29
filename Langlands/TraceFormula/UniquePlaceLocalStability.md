# Local stability at a place with one place above

Module `Langlands.TraceFormula.UniquePlaceLocalStability`, namespace `Langlands.TraceFormula`.
It contains

- the proposition `CyclicUniquePlaceLocalStabilityStatement.{uF, uE, uW}`;
- its proof `cyclicUniquePlaceLocalStability`.

## Statement

The binders are those of `CyclicStableCuspidalSpectralComparisonStatement` that concern the
place `v`. Let `F : Type uF` and `E : Type uE` be number fields with compact adele quotients,
`σ : E ≃ₐ[F] E` and `l : ℕ` with `IsCyclicAlgebra σ l`, `v : Langlands.Global.FinitePlace F`
and `w : FinitePlacesAbove E v` with `∀ w', w' = w` (a single place above `v`). Let
`T : CuspidalOperatorRealization E r` have `σ`-stable class (`T.isoClass.IsGaloisStable σ`),
and let `P : CuspidalSpectralPresentation.{uE, uW} T` have irreducible and admissible local
component `Π_w = P.localComponent w.1`.

The local objects come from `CyclicStableCuspidalSpectralComparisonStatement`, copied
verbatim. `F_v ⊗_F E` gets its module topology over `F_v`, and the instance block on the
general linear groups is the same. `σv = Algebra.TensorProduct.congr AlgEquiv.refl σ`, and
`PiV` is `Π_w` composed with `Matrix.GeneralLinearGroup.map` of the `w`-component of
`finiteTensorMap v`. The statement concludes

`Representation.IsIrreducible PiV ∧ Langlands.IsAdmissible PiV ∧ Nonempty (SigmaIntertwiner σv (r + 1) PiV)`.

So `PiV` is irreducible, admissible and isomorphic to its `σv`-conjugate, as a
representation of `GL_{r+1}(F_v ⊗_F E)`. The five `AddCommGroup` instances on the form spaces
are the constants of `Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement`,
made local here, so the local objects are literally those of that statement.

## Mathematical content

At a place with a single place above it, `F_v ⊗_F E` is the completion `E_w`, and `id ⊗ σ`
becomes the extension of `σ` to `E_w`. So `PiV` is `Π_w` read on `GL_{r+1}(E_w)`, and its
`σv`-stability is the stability of `Π_w` under the extension of `σ`. The class of `T` equals
its `σ`-conjugate, so the local component at `w` of the conjugate, which is `Π_w`
transported along the extension of `σ`, is equivalent to `Π_w`. This
is the local input used at the place with one place above in Arthur–Clozel 1989, Chapter 1,
§6.3(b) (printed p. 57). Identity (6.5) there is an identity of global traces: the twisted
trace `trace(Π(φ) I_σ)` is that of the cuspidal representation `Π` of `G(A_{k'})`. After
factorization over the places, the twisted trace of the `σ`-stable local component `Π_w` is
the factor of that global trace at the place with one place above.

## Proof

`IsCyclicAlgebra.isGalois` makes `E/F` Galois. The isomorphism
`ψ = uniquePlaceTensorEquiv w hw : F_v ⊗_F E ≃ₐ[F_v] E_w` is the `w`-component of
`finiteTensorMap v`. It is continuous in both directions (`continuous_uniquePlaceTensorEquiv`,
`continuous_uniquePlaceTensorEquiv_symm`). All three are in the module
`Langlands.Global.AdelicFunctoriality.UniquePlaceTensor`. `BaseChange.generalLinearRingEquiv`
turns `ψ` into a topological group isomorphism
`c : GL_{r+1}(F_v ⊗_F E) ≃ₜ* GL_{r+1}(E_w)` with `PiV = Π_w ∘ c`, which holds entrywise by
definition. Hence `PiV` is irreducible (`isIrreducible_comp_continuousMulEquiv_iff`) and
admissible (`isAdmissible_comp_continuousMulEquiv`).

For the intertwiner, let `τ = uniquePlaceCompletionAutEquiv w hw σ` be the extension of `σ` to
`E_w`. By `uniquePlaceTensorEquiv_congr`, `c (σv g) = τ (c g)` entrywise. The published
`CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_galoisConjugate` is applied with
`U = T`, `Q = P` and the stability hypothesis, which is `IsGaloisConjugate σ T.isoClass
T.isoClass`. It gives an equivalence `X : Π_w ∘ τ⁻¹ ≃ Π_w`. Its intertwining relation at
`τ (c g)` reads `X ∘ Π_w(c g) = Π_w(τ (c g)) ∘ X`, because `τ⁻¹ (τ x) = x`
(`entrywiseAut_mul_apply`, `entrywiseAut_one_apply`). Since `τ (c g) = c (σv g)`, this is
`X ∘ PiV(g) = PiV(σv g) ∘ X`. So the underlying linear equivalence of `X` is a `σv`-intertwiner
of `PiV`. The final step uses explicit `congrArg` chains instead of rewriting.

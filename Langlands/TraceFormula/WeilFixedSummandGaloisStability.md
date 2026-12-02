# Galois stability and unitarity for the realization of a Weil cuspidal summand

Throughout, `L/K` is a finite extension of number fields, the adelic additive quotient of `L`
is compact, `W = Res_{L/K} GL_{r+1}` is connected reductive, and `T → W` is a central split
torus with injective character restriction of finite-index image. `S` is the full
almost-everywhere cuspidal subspace of `L²` of the positive rational quotient of `W(𝔸_K)`,
with its right regular action `π`. For `σ ∈ Gal(L/K)`, `Θ` is the adelic automorphism of
`W(𝔸_K)` induced by `σ` (`adelicAut K (unitGaloisAut K L GLᵣ σ)`), assumed to preserve the
positive rational subgroup and the quotient measure, and `IΘ` is the induced twisting operator
on `L²`. A cuspidal operator realization `R` of `GL_{r+1}` over `L` comes with a linear map `Ψ`
from its space to `S` sending each vector to the `L²` class of the function it induces on
`[W]` (`IsWeilFormClass`).

## Statements

* `weilMatrixPoint_adelicAut_symm`: in the matrix coordinates of `GL_{r+1}(𝔸_L)`, the inverse
  `Θ⁻¹` is the entrywise automorphism `σ⁻¹`. This is the inverse form of the twist identity
  `generalLinearWeilAdelicTwist`.
* `weilCuspidalRealization_hasUnitaryCentralCharacter`: if `R` and `Ψ` are as above, then `R`
  has a unitary central character (`HasUnitaryCentralCharacter`).
* `cuspidalOperatorRealization_eq_of_realization_eq`: two cuspidal operator realizations with
  the same underlying operator realization are equal. [Cuspidal twist identities](../Automorphic/CuspidalTwistIdentities.md)
* `WeilFixedSummandGaloisStableStatement`, proved by `weilFixedSummandGaloisStable`: let `P`
  be an irreducible closed summand of `S` (`IsIrreducibleClosedSummand π P`) such that `IΘ`
  carries every vector of `P` to a vector of `P`. If `R` and `Ψ` are as above and `Ψ` takes
  values in `P`, then the class of `R` is `σ`-stable (`R.isoClass.IsGaloisStable σ`).

The module `WeilCuspidalRealizationTwistInvariant` proves the converse direction of the last
statement: for a `σ`-stable class, `IΘ` preserves the closure of the image of `Ψ`.

## Proofs

**Unitarity.** The cuspidal comparison `cuspidalEquiv` identifies `S` with the full
almost-everywhere cuspidal subspace `S_L` of `L²` of the positive scalar quotient of
`GL_{r+1}(𝔸_L)`, and `isWeilFormClass_iff` turns the Weil form classes of `Ψ` into
`GL_{r+1}` form classes (`IsGeneralLinearFormClass`) of `cuspidalEquiv⁻¹ ∘ Ψ`.
`GlobalizationIdentification.hasUnitaryCentralCharacter_of_formClass` then gives the unitary
central character.

**Galois stability.** Transport `P` along the comparison to `P_L = P.comap cuspidalEquiv`;
`IsIrreducibleClosedSummand.comap_symm_of_intertwining`, with the intertwining of the right
actions from `cuspidalEquiv_rightAction`, shows that `P_L` is an irreducible closed summand of
`S_L`. Let `A` be the space of forms attached to `P_L` (`summandForms`): stable automorphic
functions on `GL_{r+1}(𝔸_L)` that are cuspidal and whose `L²` class lies in `P_L`.

1. Every vector of `R` is cuspidal, and its class, transported by `isWeilFormClass_iff`, lies
   in `P_L`; so the space of `R` is contained in `A`.
2. Let `R' = R ∘ σ⁻¹` be the arithmetic pullback of `R` along `σ⁻¹`
   (`CuspidalOperatorRealization.arithmeticComap`). A vector of `R'` is the pullback `f'` of a
   vector `f` of `R`. Let `F₀` be the continuous function on the quotient representing the
   class `Ψ f`. Then `F₀ ∘ Θ⁻¹` is continuous, agrees with the function induced by `f'`
   (by `weilMatrixPoint_adelicAut_symm` and `evaluate_arithmeticComapEquiv`), and represents
   `IΘ (Ψ f)` almost everywhere (`twistOperator_coeFn`, with `Θ⁻¹` measure preserving on the
   quotient). By hypothesis this class lies in `P`; so the space of `R'` is contained in `A`
   as well.
3. By `generalLinearSummandFormsIrreducible`, every operator realization contained in `A` is
   zero or equal to `A`. Cuspidal operator realizations are nonzero (`space_nontrivial`), so
   both `R` and `R'` have space `A`. Hence `R' = R`, so the Galois conjugate class
   `galoisConj σ R.isoClass`, which is the class of `R'`, equals the class of `R`, and
   `isGaloisStable_iff` concludes.

## Origin

Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en caractéristique non
nulle* (2011), II.6.4 (printed p. 120), observe that the twisting operator `I_σ` sends a
cuspidal automorphic representation `Π` in the cuspidal spectrum to a representation
isomorphic to `Π^σ`, so that by multiplicity one `I_σ` preserves `Π` when `Π` is `σ`-stable;
the twisted trace is then a sum over the `σ`-stable `Π`. The statement here is the converse
step used to read off a `σ`-stable cuspidal representation from a summand that the twist
carries into itself. It is derived content, formulated for this Library's operator
realizations and the comparison between `Res_{L/K} GL_{r+1}` over `K` and `GL_{r+1}` over `L`.

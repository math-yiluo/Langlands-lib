# Calibration in the supplied local field models

## Setting

Let `K` be a number field, `L` a finite-dimensional field extension of `K`
(only the field and algebra structures are used), `v₀` a finite place of
`K`, `A = K_{v₀}` the completion and `B = A ⊗_K L` the local base change
algebra `LocalBaseChangeAlgebra K L (Sum.inr v₀)`. The statement
`DistinguishedLocalCalibrationStatement K L v₀` quantifies over

* a `K`-algebra automorphism `globalTwist` of `L`, with localization
  `id ⊗ globalTwist` on `B` (`localGalois`);
* a prime `p`, two `p`-adic fields `F`, `E` (`PadicField p`) with `E` an
  `F`-algebra compatible with the `ℚ_p`-structures, an `F`-algebra
  automorphism `σ` of `E` and natural numbers `degree`, `r`, with
  `IsCyclicAlgebra σ degree`;
* ring isomorphisms `eF : A ≃ F` and `eE : B ≃ E`, continuous in both
  directions, such that `eE` restricts to `eF` on `A` and carries
  `id ⊗ globalTwist` to `σ`.

Let `κF : GL_{r+1}(A) ≃ GL_{r+1}(F)` and `κE : GL_{r+1}(B) ≃ GL_{r+1}(E)` be
the induced topological group isomorphisms (`generalLinearRingEquiv`),
`μF`, `μE` the spherical Haar measures `sphericalHaar F r`,
`sphericalHaar E r`, and `μA`, `μB` their images under `κF⁻¹`, `κE⁻¹`.

## Statement

1. `μA` and `μB` are Haar measures.
2. If functions `φ` on `GL_{r+1}(E)` and `f` on `GL_{r+1}(F)` are concordant
   for `(σ, degree, μF, μE)` (`AreConcordant`), then `φ ∘ κE` and `f ∘ κF`
   are concordant for `(id ⊗ globalTwist, degree, μA, μB)`.
3. For `δ ∈ GL_{r+1}(B)` and `γ ∈ GL_{r+1}(A)` norm associated for
   `id ⊗ globalTwist` and `degree`, with `γ` regular elliptic, there are
   Schwartz–Bruhat functions `φ` on `GL_{r+1}(E)` and `f` on `GL_{r+1}(F)`
   such that `φ` and `f` are concordant for `(σ, degree, μF, μE)`,
   `ConcordAt σ degree μF μE φ f (κE δ) (κF γ)` holds, `f(κF γ) = 1`, and
   `f ≥ 0` everywhere.

The pair in item 3 is used as a calibration: a concordant pair whose
ordinary member does not vanish at the transported norm.

## Proof

`distinguishedLocalCalibration` proves the statement. Item 1 is the image
of a Haar measure under a topological group isomorphism. For item 2, `μA`
and `μB` map back to `μF` and `μE`, and `areConcordant_pullback_ringEquiv`
transports concordance along the two coefficient isomorphisms; its
continuity hypotheses for the algebra maps hold because `B` and `E` carry
the module topologies (`LocalBaseChangeAlgebra.isModuleTopology`,
`isModuleTopology_padic_extension`). For item 3,
`generalLinearRingEquiv_isNormAssociated_iff` and
`generalLinearRingEquiv_isRegularElliptic_iff` transport norm association
and regular ellipticity to `(κE δ, κF γ)`. Then
`positiveRegularConcordance`, applied to `σ`, the spherical measures and
the regular semisimple norm `κF γ` with the whole group as neighborhood,
gives a concordant pair with `f(κF γ) = 1` and `f ≥ 0`; `ConcordAt` at the
pair is the second component of `AreConcordant`.

## Sources

Norm association and concordance are the notions of Henniart–Lemaire
(2011), I.2.4–I.2.5, and Arthur–Clozel (1989), Ch. 1, §§1–3, as formalized
in `Langlands.BaseChange`. The statement is an internal transport of these
notions along the coefficient isomorphisms, combined with
`positiveRegularConcordance`.

# Fixing the central character in the twisted trace globalization

Module `Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction`, namespace
`Langlands.TraceFormula`.

- `SigmaEllipticTwistedTraceCentralCharacterReductionStatement.{uF, uE, uR, uW}` is the proposition
  `SigmaTwistedTraceGlobalizationStatement → SigmaEllipticTwistedTraceGlobalizationStatement`, at
  the same universes.
- `sigmaEllipticTwistedTraceCentralCharacterReduction` proves it.

The premise `Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement` gives a σ-stable cusp
with unitary central character, supercuspidal above `v₁` and `v₂`, whose component `Π_w` has nonzero
twisted trace at a given test function. It fixes no central character and puts no condition on
orbital integrals. The conclusion `SigmaEllipticTwistedTraceGlobalizationStatement` asks in
addition that `Π_w`, read on `GL_n(F_v ⊗_F E)`, has the prescribed unitary central character `χ`.
The hypothesis `SigmaOrbitalIntegralsVanishOffElliptic σv l μ ⇑φ` of
`SigmaEllipticTwistedTraceGlobalizationStatement` is not used by the proof.

## Notation

- `n = r + 1`;
- `e : F_v ⊗_F E ≅ E_w` is `tensorUniqueCompletion v w hw` (`tensorAtW`), and `N = N(w)`;
- `d = degreeAtW v w hw r` is the degree `g ↦ ord_w (e (det g))` of the module
  `Langlands.Group.GL.DeterminantNormDegree`, so that `‖e (det g)‖ = N^{-d(g)}`;
- `ϖ` is the central scalar matrix of `e⁻¹` of the uniformizer of `CompletionPadic.topologicalData w`,
  so `d(ϖ) = n`;
- `Z₀` is the subgroup of central elements of degree `0`.

## The proof

1. **Local data.** Several facts about `d`, `ϖ` and `Z₀` hold:
   - `d` is locally constant (`isLocallyConstant_detDegree`) and additive (`detDegree_mul`);
   - every central degree is divisible by `n` (`detDegree_central`);
   - `Z₀` is compact (`isCompact_detDegree_eq_zero`, with `isCompact_norm_eq_one_units`).

   `exists_averagingSubgroup` gives `U ≤ Z₀` of finite index on which `χ` is trivial and under whose
   left translations `φ` is invariant. Here `χ` is the central character of `τ`. `U` is normal in
   `Z₀` because the centre is commutative (`center_subgroupOf_normal`). `exists_finset_sliceTest`
   gives a finite `s` with `φ = ∑_{k ∈ s} 1_{d = k} φ`.
2. **Choice of a residue.** With `Q = quotientRepresentatives Z₀ U`, some central fold
   `ψ_j = centralFold d hd n Q ϖ χ s j φ` with `j < n` has `tr (τ(ψ_j) ∘ A) ≠ 0`
   (`exists_twistedDistribution_centralFold_ne_zero`).
3. **The trace formula.** The premise applied to `ψ_j`, `τ` and `A` gives `T'`, `P'` and an
   isomorphism `A''` with `tr (Π'_w(ψ_j) ∘ A'') ≠ 0`. All remaining steps are in
   `conclusion_of_centralFold`.
4. **The central character of `Π'_w`.** `exists_unitary_centralCharacter_localRepAtW` gives a
   unitary central character `ω'` of `Π'_w` on `GL_n(F_v ⊗_F E)`. On a central `z` it is the
   component at `w` of the central character of `T'`, evaluated at `e(z)`. The proof uses
   `CuspidalSpectralPresentation.localComponent_hasCentralCharacter` and
   `LocalRealization.representation_scalar_of_hasCentralCharacter`. Then
   `centralFold_consequences` gives two facts:
   - `ω' = χ` on `Z₀`;
   - for every `x ≠ 0` with `xⁿ = χ(ϖ) ω'(ϖ)⁻¹`, `∑_{k ≡ j} x^k tr (Π'_w(1_{d = k} φ) ∘ A'') ≠ 0`.
5. **Fourier inversion.** Take `y = χ(ϖ) ω'(ϖ)⁻¹`, which has modulus `1`, and `x = exp(log y / n)`.
   `exists_rootOfUnity_twist_sum_ne_zero`, with the primitive root `ζ = exp(2πi/n)`, gives `m < n`
   with `∑_{k ∈ s} t^k tr (Π'_w(1_{d = k} φ) ∘ A'') ≠ 0`, where `t = x ζ^{-m}`. Then `‖t‖ = 1` and
   `tⁿ = y`.
6. **The unramified twist.** Let `s₀ = -log t / log N`. Then `Re s₀ = 0` and `exp(-s₀ log N) = t`.
   Let `η = normPower E s₀`, the Hecke character `‖·‖^{s₀}`. Its determinant character at `w`, read
   on `GL_n(F_v ⊗_F E)`, is `g ↦ t^{d(g)}` (`normPower_finiteLocalDeterminant_map`).
7. **Conclusion** (`twistedCusp_conclusion`). The twisted cusp `T = T' ⊗ (η ∘ det)` with presentation
   `P' ⊗ η` (`CuspidalSpectralPresentation.heckeDeterminantTwist`) has the required properties.
   - **Unitary central character** (`hasUnitaryCentralCharacter_heckeDeterminantTwist`): the
     central character is `η^n ω_{T'}`, by `heckeDeterminantTwist_hasCentralCharacter` and
     `norm_normPower_of_re_eq_zero`.
   - **σ-stable class**: by `CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist` and
     `HeckeCharacter.comap_normPower_algEquiv`.
   - **Supercuspidal above `v₁` and `v₂`**: by `heckeDeterminantTwistSupercuspidal`.
   - **Irreducible and admissible at `w`**: by the `heckeDeterminantTwist_localComponent_*_iff`
     lemmas.

   The component at `w`, read on `GL_n(F_v ⊗_F E)`, is isomorphic to `Π'_w ⊗ (t^{d})`. This
   isomorphism comes from `heckeDeterminantTwistLocalComponentEquiv`,
   `LocalRealization.heckeDeterminantTwistRepresentationEquiv`, `Representation.Equiv.compHom` and
   `twistCompEquiv`. Through it:
   - it is admissible (`isAdmissible_twist_iff`, `isAdmissible_of_equiv`);
   - it has central character `χ` (`hasCentralCharacterRep_twist_of_degree`, using `tⁿ = y` and
     `ω' = χ` on `Z₀`);
   - it carries the isomorphism `(A''.twist _ _).transport _` onto its σ-conjugate. The character
     `t^{d}` is σ-invariant by `degreeAtW_entrywiseAut`, which comes from
     `norm_tensorUniqueCompletion_congr`;
   - its twisted trace at `φ` is `∑_{k ∈ s} t^k tr (Π'_w(1_{d = k} φ) ∘ A'') ≠ 0`, by
     `twistedDistribution_twist_ne_zero_of_degree` and `twistedDistribution_eq_of_equivalent`.

The theorem is proved without any hypothesis beyond those of the two statements. Its axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## Other declarations

- `center_mul_comm`, `center_subgroupOf_normal`: commutativity of the centre.
- `tensorAtW`, `tensorAtW_apply`, `wMap`, `degreeAtW`, `localRepAtW`, `localTwistAtW`, `sigmaV`:
  abbreviations for the map at `w`, the degree, the component at `w` read on `GL_n(F_v ⊗_F E)`, the
  determinant character at `w` of a Hecke character, and `id ⊗ σ`.

## Provenance

The statement is derived: it is the implication between two propositions of the Library, and it
is not a statement of the literature. Its proof is a construction of the Library. It forms a
finite weighted average of the determinant-degree slices `1_{d = k} φ` of the test function over
`Z₀ / U`, uses the orthogonality of characters of a finite group to match the central character
on the units, and uses a discrete Fourier inversion over `ℤ / n` to select a unitary unramified
determinant twist `‖·‖^{s}` that matches it at the uniformizer.

The literature works with a fixed central character from the start, so this step does not occur
there. The related passages are the following.

- Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*,
  Annals of Mathematics Studies 120 (1989), Chapter 1, Lemma 2.5 (printed pp. 13–15), is the
  simple twisted trace formula with a fixed central character. A unitary character of the adelic
  centre is fixed before the lemma, the test functions transform under the centre by its inverse,
  and the trace is taken on the space of cusp forms with that central character. This is
  background for the conclusion of the implication.
- Arthur–Clozel, Chapter 1, §6.3 (b) (printed pp. 56–57), applies that formula to a pseudo-coefficient
  of a σ-discrete representation and obtains a σ-stable cuspidal representation with the given
  component, supercuspidal at an auxiliary split place. All central characters are assumed
  trivial there. This is the application corresponding to the conclusion, in the case of trivial
  central character.
- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique non
  nulle*, Mém. SMF 124 (2011), II.6.16 (printed pp. 131–132), is the analogue of that existence
  step over global fields of positive characteristic (II.6.1, printed p. 118). Its input is a
  σ-discrete representation with a pseudo-coefficient, and the global central character is fixed
  through the space of cusp forms with that character. The statement here is over number fields,
  for an arbitrary Schwartz–Bruhat test function with nonzero twisted trace, and with the
  split-place conditions of the two Library propositions.
- Henniart–Lemaire, I.2.9–I.2.10 (printed pp. 22–23) and II.2.6 (printed p. 66), give the local
  operation that the central fold replaces: the map `φ ↦ φ_χ`, `φ_χ(δ) = ∫_{E^×} χ(z) φ(zδ) dz`,
  from compactly supported locally constant functions on `GL_n(E)` onto the functions that are
  compactly supported modulo the centre and transform by `χ⁻¹` under it. The central fold
  `ψ_j(g) = ∑_z χ(z) 1_{d = j}(g) φ(z g)` is a finite sum of the same shape. Its `z` runs over the
  products `u ϖ^a` with `u` in the representatives of `Z₀ / U` and finitely many `a`, and it is cut
  off to the slice `d = j`, so it stays compactly supported.

The PDF page is the printed page plus 14 for Arthur–Clozel and plus 8 for Henniart–Lemaire.

# Reduction of the regular cuspidal cyclic lift to the spectral comparison (proof)

Module `Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction`, namespace
`Langlands.TraceFormula`. The theorem

- `cuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction :
  CuspidalCyclicBaseChangeRegularLiftAnyDegreeReductionStatement.{u, uV, uW}`

proves the implication

`CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW} →
  Langlands.BaseChange.RegularNormTraceNonvanishingStatement.{u, u, u} →
  CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW}`

stated in `Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegreeReductionStatement`.
It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The proof runs with
`set_option maxHeartbeats 2000000`: the local instance blocks at a place are elaborated several
times.

The module declares five `local instance`s of `AddCommGroup`, `Submodule.addCommGroup _`, on the
form spaces and on the carrier of a `LocalRealization`, as in the three statement modules, and a
private lemma `eq_div_mul_of_mul_eq`: from `b ≠ 0` and `b * x = a * y`, `x = a / b * y`.

## The proof

Unfold the reduction statement and the target, introduce the data of the target and apply the
spectral comparison `hE` to it. This gives `k`, `hk : k ≤ 1`, `T`, `P`, the global clause
`hglob`, the split clause `hsplit` and the clause `hone` at the places with one place above.

1. **`k ≠ 0`.** If `k = 0`, take the local field structure at `v₁`, a place `w` above `v₁`
   (`finitePlacesAbove_nonempty`) and the split clause at `v₁`, `w` (`v₁` splits by hypothesis).
   It gives `hπ`, `a ≠ 0` and, for the Haar measure `Measure.haar` and every `f`, an identity
   whose left side is the empty sum. The lemma `CharacterSeparation.exists_distribution_ne_zero`
   (module `Langlands.Representation.Character.ProportionalSeparation`) gives `f` with
   `tr π_{v₁}(f) ≠ 0` for the irreducible `π_{v₁}`. Then `0 = a · tr π_{v₁}(f)` contradicts
   `a ≠ 0`. With `hk`, `k = 1`.
2. **The lift.** Take `T 0` and `P 0`. Clauses 1, 2, 3 and 6 of the target are the four parts of
   `hglob 0`.
3. **Split places.** At a split `v` and `w | v`, with the local field and Borel structures at
   `v`, `hsplit v hv w` gives `hπ`, `hT`, the irreducibility `hirr` of the pulled back
   components, `b`, `a ≠ 0` and the identity. The sum over `Fin 1` is its single term (`simpa`),
   and `CharacterSeparation.nonempty_equiv_of_distribution_proportional` (same module), applied
   with `Measure.haar`, `hT 0`, `hπ`, `hirr 0`, the irreducibility of `π_v` and `b 0`, gives the
   equivalence of clause 4.
4. **Places with one place above.** At `v` and `w` with `∀ w', w' = w`, `hone v w hw` (after
   `dsimp only`, which unfolds the `let` of `σv`) gives `hπ`, `hP`, `A`, `b`, `a ≠ 0` and the
   identity `hid`. With the instance block of the target at `v`, the proof supplies `hπ`,
   `hP 0`, `A 0` and the constant `a / b 0`.
   - `CharZero K_v` holds because `algebraMap K K_v` is injective
     (`charZero_of_injective_algebraMap`), and `IsCyclicAlgebra σv l` is
     `cyclicAlgebraBaseChange K L K_v σ l hcyc` (module
     `Langlands.BaseChange.CyclicAlgebraBaseChange`).
   - `b 0 ≠ 0`: if `b 0 = 0`, the nonvanishing statement `hNV` at `K_v`, `K_v ⊗[K] L`, `σv`,
     `n = r + 1` (positive by `Nat.succ_pos`), `π_v` and `Measure.haar` gives `f` with regular
     support, vanishing orbital integrals at the non-norms, norm determinants and
     `tr π_v(f) ≠ 0`; the second half of `regularTransfer` (module
     `Langlands.BaseChange.RegularTransfer`) for the Haar measures gives `φ` with `σv`-regular
     support concordant with `f`; `hid` at this pair, with the sum over `Fin 1` reduced to one
     term and `b 0 = 0`, reads `0 = a · tr π_v(f)`, a contradiction.
   - So `a / b 0 ≠ 0` (`div_ne_zero`). For given Haar measures and a pair `(φ, f)` as in
     `IsRegularSigmaLift`, `hid` gives `b 0 · tr (Π_w(φ) ∘ A 0) = a · tr π_v(f)`, and
     `eq_div_mul_of_mul_eq` gives `tr (Π_w(φ) ∘ A 0) = a / b 0 · tr π_v(f)`. The two sides of
     `hid` and of the goal differ only in the instance terms of the local blocks (the statement
     modules declare their own local instances, equal by unfolding); `congr 2` closes the two
     comparisons.

## Mathematical content

The argument is that of the page of the reduction statement: the list of lifts is not empty
because the character of the supercuspidal, hence irreducible admissible, component at `v₁` is
not zero; proportional characters of irreducible admissible representations give the
isomorphisms at the split places (Bernstein–Zelevinsky 1976, Corollary 2.20, in proportional
form); and a regularly supported function near the norms with nonzero trace, transferred by
regular transfer (Henniart–Lemaire 2011, I.2.5, printed pp. 17–18), shows that the coefficient
of the twisted trace is not zero at a place with one place above.

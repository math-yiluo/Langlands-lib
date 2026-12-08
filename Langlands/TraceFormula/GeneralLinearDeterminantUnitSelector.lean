import Langlands.TraceFormula.DeterminantSliceSpectralSelection
import Langlands.BaseChange.CyclicInductionGaloisSelectionTest
import Langlands.BaseChange.DiscreteSeriesEllipticTraceSum
import Langlands.JacquetLanglands.TransferInputs.MatchingTwists
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTestReduction

/-!
# A discrete-series selector on the determinant-unit slice

The compact lift of a pseudo-coefficient can be cut to `|det| = 1` while keeping
a nonzero trace on the reference series and vanishing at regular nonelliptic
orbits. At a finite completion, the same cutoff selects unitary unramified
determinant twists among generic unitarizable representations.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory HarmonicAnalysis Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.GeneralLinear Langlands.Global Langlands.Plancherel
open Langlands.TraceFormula.DiscreteSeriesSelection Multiplicative
open scoped BigOperators

universe u uV uW

/-- At a finite completion a square-integrable irreducible representation has a
selector supported at `|det| = 1`, with nonzero trace on the reference and vanishing
orbital integrals at regular nonelliptic elements. The selection property holds
both for the universe of the reference and for a prescribed carrier universe. -/
def GeneralLinearDeterminantUnitSelectorStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (v : FinitePlace K) (r : ℕ),
    letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
    ∀ (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ.IsHaarMeasure]
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) V) (hτ : IsAdmissible τ),
      τ.IsIrreducible → IsSquareIntegrable τ →
      ∃ φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K)),
        (∀ g, φ g ≠ 0 → determinantNorm (v.adicCompletion K) (r + 1) g = 1) ∧
        OrbitalIntegralsVanishOffElliptic μ ⇑φ ∧ Character.distribution μ τ hτ φ ≠ 0 ∧
        SelectsUnitaryUnramifiedTwists.{u, uV, uV} τ μ φ ∧
        SelectsUnitaryUnramifiedTwists.{u, uV, uW} τ μ φ

set_option maxHeartbeats 1500000 in
/-- Normalize a pseudo-coefficient that annihilates proper parabolic inductions.
The determinant-unit cutoff is a root-of-unity average on its support. The
reference trace is a sum of zeros and ones with a nonzero identity term. -/
theorem generalLinearDeterminantUnitSelector :
    GeneralLinearDeterminantUnitSelectorStatement.{u, uV, uW} := by
  intro K _ _ v r
  classical
  let F := v.adicCompletion K
  let G := GeneralLinear (r + 1) F
  let : ValuativeRel F := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField F := (CompletionPadic.topologicalData v).localField
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  intro μ _ V _ _ τ hτ hirr hsq
  let := centralQuotientMeasurableSpace F (r + 1)
  have := centralQuotientBorelSpace F (r + 1)
  obtain ⟨μZ, hμZ⟩ := exists_isHaarMeasure_centralQuotient F (r + 1)
  obtain ⟨c, -⟩ := (hsq μZ).2
  let χ := c.character
  let ρ := universeLiftRepresentation.{max u uW} τ
  have eρ : τ.Equiv ρ := universeLiftEquiv τ
  have hρ := (isAdmissible_universeLift_iff τ).mpr hτ
  have hρirr := (isIrreducible_universeLift_iff τ).mpr hirr
  have hρsq := (isSquareIntegrable_iff_of_equiv eρ).mp hsq
  have hτχ : HasCentralCharacterRep τ χ := c.acts
  have hρχ := hτχ.of_equiv eρ
  have hPW : TwistedTracePaleyWienerStatement.{u, u, max u uV uW} :=
    TwistedLeviPaleyWiener.twistedTracePaleyWiener_of_jacquetDescent_discrete
      TwistedLeviPaleyWiener.twistedLeviJacquetDescent
      TwistedLeviPaleyWiener.twistedLeviDiscretePaleyWiener
  obtain ⟨f₀, hpc₀, hprop₀⟩ := exists_pseudoCoefficient_properInducedCharacter_eq_zero
    hPW F (r + 1) (Nat.succ_pos r) _ ρ hρ hρirr hρsq χ hρχ μ
  obtain ⟨f, hpc, hprop, hnorm⟩ :=
    determinantSlicePseudoCoefficientNormalization F (r + 1) (Nat.succ_pos r) μ _ ρ hρ hρirr
      χ f₀ hpc₀ hprop₀
  let δ := determinantOrder F (r + 1)
  have hδloc : IsLocallyConstant δ := isLocallyConstant_determinantOrder
  have hδc : Continuous δ := hδloc.continuous
  have hδnorm (g : G) : determinantNorm F (r + 1) g = 1 ↔ δ g = 1 :=
    (BaseChange.determinantNorm_eq_one_iff g).trans toAdd_eq_zero
  let φ := ConcordanceLocalization.cutoff
    ((isClopen_discrete ({1} : Set (Multiplicative ℤ))).preimage hδc) f
  have hφ (g : G) : φ g = if δ g = 1 then f g else 0 := by
    change ConcordanceLocalization.cutoff _ f g = _
    rw [ConcordanceLocalization.cutoff_apply]
    by_cases hg : δ g = 1 <;> simp [hg]
  have hsupp (g : G) (hg : φ g ≠ 0) : determinantNorm F (r + 1) g = 1 := by
    contrapose! hg
    rw [hφ, ite_eq_right (fun h => hg ((hδnorm g).2 h))]
  -- The central degrees are exactly the multiples of the rank.
  obtain ⟨a, ha⟩ := fieldOrderUnits_surjective F (ofAdd (1 : ℤ))
  let z₁ : Subgroup.center G := scalarToCenter a
  have hz₁ : δ z₁ = ofAdd ((r + 1 : ℕ) : ℤ) := by
    change fieldOrderUnits F (Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) a)) = _
    rw [Matrix.GeneralLinearGroup.det_scalar, map_pow, ha, Fintype.card_fin, ← ofAdd_nsmul,
      nsmul_eq_mul, mul_one]
  have hdiv (z : Subgroup.center G) : ((r + 1 : ℕ) : ℤ) ∣ (δ z).toAdd := by
    have hz : (z : G) ∈ Subgroup.center (GeneralLinear (r + 1) F) := z.property
    simp only [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨t, ht⟩ := hz
    refine ⟨(fieldOrderUnits F t).toAdd, ?_⟩
    change (fieldOrderUnits F (Matrix.GeneralLinearGroup.det (z : G))).toAdd = _
    rw [← ht, Matrix.GeneralLinearGroup.det_scalar, map_pow, toAdd_pow, Fintype.card_fin,
      nsmul_eq_mul]
  have hf (g : G) (hfg : f g ≠ 0) (hg : ((r + 1 : ℕ) : ℤ) ∣ (δ g).toAdd) : δ g = 1 := by
    obtain ⟨j, hj⟩ := hg
    have hzg : δ (((z₁ ^ (-j) : Subgroup.center G) : G) * g) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [map_mul, Subgroup.coe_zpow, map_zpow, hz₁, toAdd_mul, toAdd_zpow, hj, toAdd_ofAdd,
        toAdd_one, smul_eq_mul]
      ring
    exact (hδnorm g).1 (hnorm.2 _ g hfg ((hδnorm _).2 hzg))
  -- The root-of-unity twists preserve the unitary central character.
  have hroot := Complex.isPrimitiveRoot_exp (r + 1) (Nat.succ_ne_zero r)
  let ζ : ℂˣ := Units.mk0 _ (hroot.ne_zero (Nat.succ_ne_zero r))
  have hζ : IsPrimitiveRoot (ζ : ℂ) (r + 1) := hroot
  have hζpow : ζ ^ (r + 1) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hζ.pow_eq_one)
  have hζunit : ‖(ζ : ℂ)‖ = 1 := hζ.norm'_eq_one (Nat.succ_ne_zero r)
  let ηk : ℕ → G →* ℂˣ := fun k => (zpowersHom ℂˣ (ζ ^ k * 1)).comp δ
  have hloc (k : ℕ) : IsLocallyConstant (fun g : G => (ηk k g : ℂ)) :=
    hδloc.comp (fun z => (zpowersHom ℂˣ (ζ ^ k * 1) z : ℂ))
  have hopen (k : ℕ) : IsOpen ((ηk k).ker : Set G) :=
    isOpen_ker_comp_degree δ hδloc (zpowersHom ℂˣ (ζ ^ k * 1))
  have hunit (k : ℕ) (g : G) : ‖(ηk k g : ℂ)‖ = 1 := by
    change ‖((ζ ^ k * 1) ^ (δ g).toAdd : ℂˣ).val‖ = 1
    rw [mul_one, Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_pow_eq_pow_val, norm_pow,
      hζunit, one_pow, one_zpow]
  have hηz (k : ℕ) (z : Subgroup.center G) : ηk k z = 1 := by
    obtain ⟨j, hj⟩ := hdiv z
    change zpowersHom ℂˣ (ζ ^ k * 1) (δ z) = 1
    rw [zpowersHom_apply, hj, mul_one, zpow_mul, zpow_natCast,
      ← pow_mul, Nat.mul_comm k (r + 1), pow_mul, hζpow, one_pow, one_zpow]
  have htwχ (k : ℕ) : HasCentralCharacterRep (twist (ηk k) ρ) χ := by
    intro z x
    change (ηk k z : ℂ) • ρ z x = (χ z : ℂ) • x
    rw [hηz k z, Units.val_one, one_smul]
    exact hρχ z x
  have htwSq (k : ℕ) : IsSquareIntegrable (twist (ηk k) ρ) :=
    hρsq.unitaryTwist _ (hopen k) (hunit k)
  have htr (k : ℕ) :
      Character.distribution μ ρ hρ (Character.weightedTest (ηk k) (hloc k) f) =
        if Nonempty ((twist (ηk k) ρ).Equiv ρ) then 1 else 0 := by
    let hadm := (htwSq k).isAdmissible
    rw [← Character.distribution_twist_weightedTest μ ρ hρ (ηk k) (hloc k) hadm]
    split_ifs with he
    · obtain ⟨e⟩ := he
      rw [Character.distribution_eq_of_equiv μ hadm hρ e]
      exact hpc.2.1
    · exact hpc.2.2 _ _ hadm ((isIrreducible_twist_iff (ηk k) ρ).2 hρirr)
        (isTemperedRep_of_isSquareIntegrable (htwSq k)) (htwχ k) (not_nonempty_iff.mp he)
  have htrne : Character.distribution μ ρ hρ φ ≠ 0 := by
    have hsum := congrArg (Character.distribution μ ρ hρ)
      (sum_weightedTest_eq_smul_cutoff δ hδc hζ 1 hloc f hf)
    rw [map_sum, map_smul] at hsum
    change (∑ k ∈ Finset.range (r + 1),
      Character.distribution μ ρ hρ (Character.weightedTest (ηk k) (hloc k) f)) =
      ((r + 1 : ℕ) : ℂ) • Character.distribution μ ρ hρ φ at hsum
    simp_rw [htr] at hsum
    intro hzero
    rw [hzero, smul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one] at hsum
    have hη₀ : ηk 0 = 1 := by
      ext g
      simp [ηk, zpowersHom_apply]
    have h₀ : Nonempty ((twist (ηk 0) ρ).Equiv ρ) :=
      ⟨equivOfRepresentationEq (by rw [hη₀, twist_one])⟩
    have hmem : 0 ∈ (Finset.range (r + 1)).filter (fun k => Nonempty ((twist (ηk k) ρ).Equiv ρ)) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.mpr (Nat.succ_pos r), h₀⟩
    exact (Nat.cast_ne_zero.mpr (Finset.card_pos.2 ⟨0, hmem⟩).ne') hsum
  have horb : OrbitalIntegralsVanishOffElliptic μ ⇑φ := by
    apply orbitalIntegralsVanishOffElliptic_of_properInducedVanishing
      (properInducedVanishingOrbital.{u, u, max u uV uW}) F (r + 1) (Nat.succ_pos r) μ φ
    intro B hB X _ _ Ξ hΞ hΞirr _ hind
    let w : ℤ → ℂ := fun j => if j = 0 then 1 else 0
    have hcut : φ = Distribution.multiplyTest
        (degreeWeight δ hδloc w) f := by
      ext g
      rw [hφ, Distribution.multiplyTest_apply, degreeWeight_apply]
      by_cases hg : δ g = 1
      · simp [w, hg]
      · have hg' : (δ g).toAdd ≠ 0 := fun h => hg (toAdd_eq_zero.mp h)
        simp [w, hg, hg']
    rw [hcut]
    exact distribution_smoothInduced_degreeWeight_eq_zero μ B Ξ hΞ hΞirr hind f
      (fun Ξ' hΞ' hirr' h' => hprop B hB X Ξ' hΞ' hirr' h') w
  have heval (g : G) : φ g = if unitDegree v (determinant g) = 1 then f g else 0 := by
    have h := (hδnorm g).symm.trans (DiscreteSeriesSelection.determinantNorm_eq_one_iff v g)
    rw [hφ]
    by_cases hg : δ g = 1
    · simp [hg, h.mp hg]
    · have h' : unitDegree v (determinant g) ≠ 1 := fun hd => hg (h.mpr hd)
      simp [hg, h']
  have hval (t : Fˣ) (ht : fieldNormUnits F t = 1) : Valued.v (t : F) = 1 := by
    obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (r + 1)) t
    have hn : determinantNorm F (r + 1) g = 1 := by
      change fieldNormUnits F (Matrix.GeneralLinearGroup.det g) = 1
      rwa [hg]
    have h := (unitDegree_eq_one_iff v (determinant g)).mp
      ((DiscreteSeriesSelection.determinantNorm_eq_one_iff v g).mp hn)
    exact hg ▸ h
  refine ⟨φ, hsupp, horb, ?_, ?_, ?_⟩
  · rwa [Character.distribution_eq_of_equiv μ hτ hρ eρ]
  · intro W _ _ π hπ hu hgen hπne
    obtain ⟨η, hη, hηunit, ⟨e⟩⟩ := determinantSliceSpectralSelection.{u, uW, uV}
      K v r _ ρ hρ χ c.isOpen_ker c.norm_eq_one μ f hpc hprop hnorm φ heval
      W π hπ (hgen.elim fun _ h => h.1) hu hgen μ hπne
    exact ⟨η, fun t ht => hη t (hval t ht), hηunit,
      ⟨(twistEquiv (η.comp determinant) eρ).trans e⟩⟩
  · intro W _ _ π hπ hu hgen hπne
    obtain ⟨η, hη, hηunit, ⟨e⟩⟩ := determinantSliceSpectralSelection.{u, uV, uW}
      K v r _ ρ hρ χ c.isOpen_ker c.norm_eq_one μ f hpc hprop hnorm φ heval
      W π hπ (hgen.elim fun _ h => h.1) hu hgen μ hπne
    exact ⟨η, fun t ht => hη t (hval t ht), hηunit,
      ⟨(twistEquiv (η.comp determinant) eρ).trans e⟩⟩

end Langlands.TraceFormula

import Langlands.TraceFormula.CompactOpenOrbitalIntegral
import Langlands.TraceFormula.AbstractSimpleWeightedStatement
import Langlands.BaseChange.RegularTransferMeasures

/-!
# Orbital integrals concentrated on one double coset

Let `G` be a second-countable locally compact group, `γ ∈ G`, `T` its centralizer and `K` a
compact open subgroup. Suppose that the conjugates `x⁻¹ γ x` meeting the support of a function
`φ` come only from `x ∈ T g₀ K`, and that `φ` takes the same value at all conjugates of
`g₀⁻¹ γ g₀` by `K`. Then the orbital integral of `φ` at `γ` is that value times the mass of the
double coset `T g₀ K` in a compatible quotient measure, which is
`μ_G(K) / μ_T(T ∩ g₀ K g₀⁻¹)` by `IsCompatible.measure_compactOpenDoubleCoset`.

* `integral_doubleCoset_indicator`: a function on `T \ G` equal to a constant on the image of
  `T g K` and to zero elsewhere is integrable, and its integral is the constant times the mass.
* `weightedOrbitalIntegral_eq_of_rigid` and `orbitalIntegral_eq_of_rigid`: the orbital
  integrals in the rigid situation above, with and without a character weight.
* `weightedOrbitalIntegral_eq_zero_of_forall` and `orbitalIntegral_eq_zero_of_forall`:
  vanishing when no conjugate of `γ` meets the support.
-/

noncomputable section

set_option linter.overlappingInstances false

open MeasureTheory Langlands.QuotientIntegration

namespace Langlands.TraceFormula

universe u

section Mass

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
variable (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
variable [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
variable (μG : Measure G) (μH : Measure H)
variable [μG.IsHaarMeasure] [μG.Regular]
variable [μH.IsHaarMeasure] [μH.Regular] [μH.IsMulRightInvariant]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)] in
/-- Membership of a coset in the part of `H \ G` belonging to the double coset of `g`. -/
theorem mk_mem_compactOpenDoubleCoset_iff (K : OpenSubgroup G) (g x : G) :
    (Quotient.mk _ x : LeftQuotient H) ∈
        compactOpenDoubleCoset H K (DoubleCoset.mk H K.toSubgroup g) ↔
      ∃ h ∈ H, ∃ k ∈ K, x = h * g * k := by
  rw [← leftQuotientMap_apply, leftQuotientMap_mem_compactOpenDoubleCoset, eq_comm,
    DoubleCoset.eq]
  rfl

open Classical in
/-- A function on `H \ G` equal to `c` on the image of the double coset `H g K` and to zero
elsewhere is integrable for a compatible quotient measure, with integral `c` times
`μ_G(K) / μ_H({h | g⁻¹ h g ∈ K})`. -/
theorem integral_doubleCoset_indicator (hH : IsClosed (H : Set G)) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μG μH ν)
    (g : G) (c : ℂ) (Φ : LeftQuotient H → ℂ)
    (hΦ : ∀ x : G, Φ (Quotient.mk _ x) =
      if ∃ h ∈ H, ∃ k ∈ K, x = h * g * k then c else 0) :
    Integrable Φ ν ∧
      ∫ q, Φ q ∂ν = c * ((μG (K : Set G) / μH {h : H | g⁻¹ * (h : G) * g ∈ K}).toReal : ℂ) := by
  classical
  set C := compactOpenDoubleCoset H K (DoubleCoset.mk H K.toSubgroup g) with hCdef
  have hΦC : Φ = C.indicator (fun _ => c) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [hΦ x, Set.indicator_apply]
      simp only [hCdef, mk_mem_compactOpenDoubleCoset_iff]
  have hCm : MeasurableSet C := (isOpen_compactOpenDoubleCoset H K _).measurableSet
  have hmass := IsCompatible.measure_compactOpenDoubleCoset H μG μH hH K hK ν hν g
  have hKfin : μG (K : Set G) ≠ ⊤ := hK.measure_lt_top.ne
  have hSopen : IsOpen {h : H | g⁻¹ * (h : G) * g ∈ K} := by
    have hc : Continuous fun h : H => g⁻¹ * (h : G) * g :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    exact K.isOpen.preimage hc
  have hSpos : μH {h : H | g⁻¹ * (h : G) * g ∈ K} ≠ 0 := by
    refine (hSopen.measure_pos μH ⟨1, ?_⟩).ne'
    simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, mul_one, inv_mul_cancel]
    exact K.one_mem
  have hCfin : ν C < ⊤ := by
    rw [hCdef, hmass]
    exact ENNReal.div_lt_top hKfin hSpos
  refine ⟨?_, ?_⟩
  · rw [hΦC, integrable_indicator_iff hCm]
    exact integrableOn_const hCfin.ne
  · rw [hΦC, integral_indicator_const c hCm, measureReal_def, hCdef, hmass, Complex.real_smul,
      mul_comm]

end Mass

section Orbital

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
variable (γ : G)
variable [MeasurableSpace (twistedCentralizer (MonoidHom.id G) γ)]
  [BorelSpace (twistedCentralizer (MonoidHom.id G) γ)]
variable [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))]
variable (μG : Measure G) (μT : Measure (twistedCentralizer (MonoidHom.id G) γ))
variable [μG.IsHaarMeasure] [μG.Regular]
variable [μT.IsHaarMeasure] [μT.Regular] [μT.IsMulRightInvariant]

local notation "T" => twistedCentralizer (MonoidHom.id G) γ

/-- **Weighted orbital integrals in the rigid case.** Let `ω` be a character trivial on the
centralizer `T` of `γ` and on the compact open subgroup `K`. Suppose that `φ` vanishes off `S`,
that every `x` with `x⁻¹ γ x ∈ S` lies in `T g₀ K`, and that `φ` is constant on the
`K`-conjugates of `g₀⁻¹ γ g₀`. Then the weighted orbital integral of `φ` at `γ`
is `ω(g₀) φ(g₀⁻¹ γ g₀) μ_G(K) / μ_T({t | g₀⁻¹ t g₀ ∈ K})`. -/
theorem weightedOrbitalIntegral_eq_of_rigid (ω : G →* Circle)
    (hω : ∀ c ∈ T, ω c = 1) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hωK : ∀ k ∈ K, ω k = 1) (φ : G → ℂ) (S : Set G) (hφS : ∀ y, φ y ≠ 0 → y ∈ S)
    (g₀ : G) (hrigid : ∀ x : G, x⁻¹ * γ * x ∈ S → ∃ t ∈ T, ∃ k ∈ K, x = t * g₀ * k)
    (hinv : ∀ k ∈ K, φ (k⁻¹ * (g₀⁻¹ * γ * g₀) * k) = φ (g₀⁻¹ * γ * g₀))
    (ν : Measure (LeftQuotient T)) (hν : IsCompatible T μG μT ν) :
    weightedOrbitalIntegral ω γ hω ν φ =
      (ω g₀ : ℂ) * φ (g₀⁻¹ * γ * g₀) *
        ((μG (K : Set G) / μT {t : T | g₀⁻¹ * (t : G) * g₀ ∈ K}).toReal : ℂ) := by
  classical
  have hval : ∀ t ∈ T, ∀ k ∈ K, (ω (t * g₀ * k) : ℂ) * φ ((t * g₀ * k)⁻¹ * γ * (t * g₀ * k)) =
      (ω g₀ : ℂ) * φ (g₀⁻¹ * γ * g₀) := by
    intro t ht k hk
    have htγ : t⁻¹ * γ * t = γ := ht
    have hconj : (t * g₀ * k)⁻¹ * γ * (t * g₀ * k) = k⁻¹ * (g₀⁻¹ * γ * g₀) * k := by
      calc (t * g₀ * k)⁻¹ * γ * (t * g₀ * k)
          = k⁻¹ * (g₀⁻¹ * (t⁻¹ * γ * t) * g₀) * k := by group
        _ = k⁻¹ * (g₀⁻¹ * γ * g₀) * k := by rw [htγ]
    rw [hconj, hinv k hk, map_mul, map_mul, hω t ht, hωK k hk, one_mul, mul_one]
  have hΦ : ∀ x : G, weightedOrbitFunction ω γ hω φ (Quotient.mk _ x) =
      if ∃ t ∈ T, ∃ k ∈ K, x = t * g₀ * k then (ω g₀ : ℂ) * φ (g₀⁻¹ * γ * g₀) else 0 := by
    intro x
    rw [weightedOrbitFunction_mk]
    split_ifs with hx
    · obtain ⟨t, ht, k, hk, rfl⟩ := hx
      exact hval t ht k hk
    · by_contra hne
      have hφ : φ (x⁻¹ * γ * x) ≠ 0 := by
        intro h0
        exact hne (by rw [h0, mul_zero])
      exact hx (hrigid x (hφS _ hφ))
  exact (integral_doubleCoset_indicator T μG μT
    (isClosed_twistedCentralizer (MonoidHom.id G) continuous_id γ) K hK ν hν g₀ _ _ hΦ).2

/-- **Orbital integrals in the rigid case.** With the hypotheses of
`weightedOrbitalIntegral_eq_of_rigid` and no weight, the orbital integral of `φ` at `γ` is
`φ(g₀⁻¹ γ g₀) μ_G(K) / μ_T({t | g₀⁻¹ t g₀ ∈ K})`, and the orbit integrand is integrable. -/
theorem orbitalIntegral_eq_of_rigid (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (φ : G → ℂ) (S : Set G) (hφS : ∀ y, φ y ≠ 0 → y ∈ S)
    (g₀ : G) (hrigid : ∀ x : G, x⁻¹ * γ * x ∈ S → ∃ t ∈ T, ∃ k ∈ K, x = t * g₀ * k)
    (hinv : ∀ k ∈ K, φ (k⁻¹ * (g₀⁻¹ * γ * g₀) * k) = φ (g₀⁻¹ * γ * g₀))
    (ν : Measure (LeftQuotient T)) (hν : IsCompatible T μG μT ν) :
    Integrable (twistedOrbitFunction (MonoidHom.id G) γ φ) ν ∧
      orbitalIntegral γ ν φ =
        φ (g₀⁻¹ * γ * g₀) *
          ((μG (K : Set G) / μT {t : T | g₀⁻¹ * (t : G) * g₀ ∈ K}).toReal : ℂ) := by
  classical
  have hval : ∀ t ∈ T, ∀ k ∈ K,
      φ ((t * g₀ * k)⁻¹ * γ * (t * g₀ * k)) = φ (g₀⁻¹ * γ * g₀) := by
    intro t ht k hk
    have htγ : t⁻¹ * γ * t = γ := ht
    have hconj : (t * g₀ * k)⁻¹ * γ * (t * g₀ * k) = k⁻¹ * (g₀⁻¹ * γ * g₀) * k := by
      calc (t * g₀ * k)⁻¹ * γ * (t * g₀ * k)
          = k⁻¹ * (g₀⁻¹ * (t⁻¹ * γ * t) * g₀) * k := by group
        _ = k⁻¹ * (g₀⁻¹ * γ * g₀) * k := by rw [htγ]
    rw [hconj, hinv k hk]
  have hΦ : ∀ x : G, twistedOrbitFunction (MonoidHom.id G) γ φ (Quotient.mk _ x) =
      if ∃ t ∈ T, ∃ k ∈ K, x = t * g₀ * k then φ (g₀⁻¹ * γ * g₀) else 0 := by
    intro x
    rw [twistedOrbitFunction_mk, MonoidHom.id_apply]
    split_ifs with hx
    · obtain ⟨t, ht, k, hk, rfl⟩ := hx
      exact hval t ht k hk
    · by_contra hne
      exact hx (hrigid x (hφS _ hne))
  exact integral_doubleCoset_indicator T μG μT
    (isClosed_twistedCentralizer (MonoidHom.id G) continuous_id γ) K hK ν hν g₀ _ _ hΦ

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (twistedCentralizer (MonoidHom.id G) γ)]
  [BorelSpace (twistedCentralizer (MonoidHom.id G) γ)]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))] in
/-- The weighted orbital integral vanishes when `φ` vanishes at every conjugate of `γ`. -/
theorem weightedOrbitalIntegral_eq_zero_of_forall (ω : G →* Circle) (hω : ∀ c ∈ T, ω c = 1)
    (φ : G → ℂ) (hφ : ∀ x : G, φ (x⁻¹ * γ * x) = 0) (ν : Measure (LeftQuotient T)) :
    weightedOrbitalIntegral ω γ hω ν φ = 0 := by
  have h0 : weightedOrbitFunction ω γ hω φ = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rw [weightedOrbitFunction_mk, hφ x, mul_zero]
  rw [weightedOrbitalIntegral, h0, integral_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (twistedCentralizer (MonoidHom.id G) γ)]
  [BorelSpace (twistedCentralizer (MonoidHom.id G) γ)]
  [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) γ))] in
/-- The orbital integral vanishes when `φ` vanishes at every conjugate of `γ`. -/
theorem orbitalIntegral_eq_zero_of_forall (φ : G → ℂ) (hφ : ∀ x : G, φ (x⁻¹ * γ * x) = 0)
    (ν : Measure (LeftQuotient T)) :
    orbitalIntegral γ ν φ = 0 := by
  have h0 : twistedOrbitFunction (MonoidHom.id G) γ φ = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rw [twistedOrbitFunction_mk, MonoidHom.id_apply, hφ x]
  rw [orbitalIntegral, twistedOrbitalIntegral, h0, integral_zero]

end Orbital

end Langlands.TraceFormula

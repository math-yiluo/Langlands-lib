import Langlands.TraceFormula.GeometricKernel.GLTwoApplication
import Langlands.TraceFormula.GeometricKernel.GLTwoPinned
import Langlands.TraceFormula.GeometricKernel.GLTwoGeometry
import Langlands.TraceFormula.GeometricKernel.GLTwoOscillation
import Langlands.Global.AdelicCanonicalProbabilityMeasure
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.TraceFormula.GeometricKernel.DescentProof
import Langlands.TraceFormula.GeometricKernel.DiagonalProof
import Langlands.TraceFormula.GeometricKernel.GLTwoCutoffProof
import Langlands.TraceFormula.GeometricKernel.GLTwoDescentProof
import Langlands.TraceFormula.GeometricKernel.GLTwoPinnedProof
import Langlands.TraceFormula.GeometricKernel.GLTwoGeometryProof
import Langlands.TraceFormula.GeometricKernel.GLTwoOscillationProof

/-! # Proof of integrability after Borel subtraction on split GL₂ over ℚ -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- A full rational sum minus the average over a probability quotient of the
parabolic sums at radical translates. If both sums are supported in a common
finite set of parabolic elements and every quotient point has a representative
moving each term by at most `ε`, the difference is at most `#T ε`. -/
theorem norm_sub_integral_le_of_finset {A : Type*} [Group A] {Γ P N : Subgroup A}
    (hPΓ : P ≤ Γ) {Λ : Subgroup N} [MeasurableSpace (LeftCosetSpace Λ)]
    (dq : Measure (LeftCosetSpace Λ)) (hdq : IsProbabilityMeasure dq)
    (F : A → ℂ) (x y : A) (K : ℂ) (S : LeftCosetSpace Λ → ℂ)
    (hK : HasSum (fun g : Γ => F (x⁻¹ * g.val * y)) K)
    (hS : ∀ n : N, HasSum (fun p : P => F (x⁻¹ * p.val * (n.val * y)))
      (S (LeftCosetSpace.mk Λ n)))
    (hSi : Integrable S dq) (R : Set N) (hR : ∀ q, ∃ n ∈ R, LeftCosetSpace.mk Λ n = q)
    (T : Finset Γ) (hTP : ∀ g ∈ T, g.val ∈ P)
    (hT : ∀ g : Γ, F (x⁻¹ * g.val * y) ≠ 0 → g ∈ T)
    (hTn : ∀ n ∈ R, ∀ g : Γ, F (x⁻¹ * g.val * (n.val * y)) ≠ 0 → g ∈ T)
    (ε : ℝ) (hε : ∀ n ∈ R, ∀ g : A, ‖F (g * (y⁻¹ * n.val * y)) - F g‖ ≤ ε) :
    ‖K - ∫ q, S q ∂dq‖ ≤ T.card * ε := by
  have hK' : K = ∑ g ∈ T, F (x⁻¹ * g.val * y) :=
    hK.unique (hasSum_sum_of_ne_finset_zero fun g hg => by
      by_contra h
      exact hg (hT g h))
  have hSn : ∀ n ∈ R,
      S (LeftCosetSpace.mk Λ n) = ∑ g ∈ T, F (x⁻¹ * g.val * (n.val * y)) := by
    intro n hn
    have hinj : Function.Injective (Subgroup.inclusion hPΓ) := Subgroup.inclusion_injective hPΓ
    have h1 : HasSum ((fun g : Γ => F (x⁻¹ * g.val * (n.val * y))) ∘ Subgroup.inclusion hPΓ)
        (S (LeftCosetSpace.mk Λ n)) := hS n
    rw [hinj.hasSum_iff] at h1
    · exact h1.unique (hasSum_sum_of_ne_finset_zero fun g hg => by
        by_contra h
        exact hg (hTn n hn g h))
    · intro g hg
      by_contra h
      exact hg ⟨⟨g.val, hTP g (hTn n hn g h)⟩, rfl⟩
  have hpt : ∀ q, ‖K - S q‖ ≤ T.card * ε := by
    intro q
    obtain ⟨n, hn, rfl⟩ := hR q
    rw [hK', hSn n hn, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ g ∈ T, ‖F (x⁻¹ * g.val * y) - F (x⁻¹ * g.val * (n.val * y))‖
        ≤ ∑ _g ∈ T, ε := Finset.sum_le_sum fun g _ => by
          have h := hε n hn (x⁻¹ * g.val * y)
          rw [norm_sub_rev]
          simpa [mul_assoc] using h
      _ = T.card * ε := by simp [Finset.sum_const, nsmul_eq_mul]
  have hint : K - ∫ q, S q ∂dq = ∫ q, (K - S q) ∂dq := by
    rw [integral_sub (integrable_const K) hSi, integral_const, probReal_univ, one_smul]
  rw [hint]
  calc ‖∫ q, (K - S q) ∂dq‖ ≤ (T.card * ε) * dq.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hpt)
    _ = T.card * ε := by simp

/-- If the cutoff equals one at `x` and vanishes at every translate by a
rational element outside `P`, the parabolic diagonal at `x` is the kernel at
`(x, x)`: take coset representatives with `1` representing the trivial coset. -/
theorem eq_of_identity_coset {A : Type*} [Group A] (Γ P : Subgroup A)
    (cut : A → ℂ) (K : A → A → ℂ) (x : A) (k : ℂ)
    (hsum : ∀ r : LeftCosetSpace (P.subgroupOf Γ) → Γ,
      (∀ c, LeftCosetSpace.mk (P.subgroupOf Γ) (r c) = c) →
      HasSum (fun c => let y := (r c).val * x
                       cut y * K y y) k)
    (h1 : cut x = 1) (h0 : ∀ g : Γ, g.val ∉ P → cut (g.val * x) = 0) :
    k = K x x := by
  classical
  let c₀ := LeftCosetSpace.mk (P.subgroupOf Γ) 1
  let r : LeftCosetSpace (P.subgroupOf Γ) → Γ := fun c => if c = c₀ then 1 else c.out
  have hout : ∀ c, LeftCosetSpace.mk (P.subgroupOf Γ) c.out = c := fun c => Quotient.out_eq c
  have hr : ∀ c, LeftCosetSpace.mk (P.subgroupOf Γ) (r c) = c := by
    intro c
    by_cases hc : c = c₀
    · simp [r, hc, c₀]
    · simp only [r, hc, ↓reduceIte]
      exact hout c
  refine (hsum r hr).unique ?_
  have hval : (fun c => let y := (r c).val * x
                        cut y * K y y) c₀ = K x x := by
    simp [r, h1]
  rw [← hval]
  refine hasSum_single c₀ fun c hc => ?_
  simp only [r, hc, ↓reduceIte]
  rw [h0, zero_mul]
  intro hP
  apply hc
  rw [← hout c]
  simp only [c₀, LeftCosetSpace.mk_eq_mk_iff, one_mul, Subgroup.mem_subgroupOf,
    Subgroup.coe_inv]
  exact inv_mem hP

/-- Enlarging the compact families of outer factors preserves Siegel membership. -/
theorem InSiegel.mono {C D : Set Points} (h : C ⊆ D) {u : ℝ} {x : Points}
    (hx : InSiegel C u x) : InSiegel D u x := by
  obtain ⟨b, hb, k, hk, h10, rfl⟩ := hx
  exact ⟨b, h hb, k, h hk, h10, rfl⟩

/-- A locally bounded left-`H`-invariant function is bounded once it is bounded
on the Siegel points of large parameter and the Siegel points cover modulo `H`. -/
theorem exists_bound_of_siegel (φ : Points → ℂ) (H : Subgroup Points)
    (hφ : ∀ C : Set Points, IsCompact C → ∃ M : ℝ, ∀ x ∈ C, ‖φ x‖ ≤ M)
    (hinv : ∀ g ∈ H, ∀ x, φ (g * x) = φ x)
    (hray : Continuous ray) (C : Set Points) (u₀ : ℝ) (hC : IsCompact C)
    (hcov : ∀ x, ∃ h ∈ H, ∃ u ≥ u₀, InSiegel C u (h * x))
    (U B₁ : ℝ) (hlarge : ∀ u ≥ U, ∀ x, InSiegel C u x → ‖φ x‖ ≤ B₁) :
    ∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B := by
  let k : Points × ℝ × Points → Points := fun p => p.1 * ray p.2.1 * p.2.2
  have hk : Continuous k :=
    (continuous_fst.mul (hray.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_snd.comp continuous_snd)
  have hK : IsCompact (k '' (C ×ˢ (Set.Icc u₀ U ×ˢ C))) :=
    (hC.prod (isCompact_Icc.prod hC)).image hk
  obtain ⟨M, hM⟩ := hφ _ hK
  refine ⟨max M B₁, fun x => ?_⟩
  obtain ⟨h, hh, u, hu, hs⟩ := hcov x
  rw [← hinv h hh x]
  by_cases hU : U ≤ u
  · exact (hlarge u hU _ hs).trans (le_max_right _ _)
  · obtain ⟨b, hb, k', hk', -, he⟩ := hs
    exact (hM _ ⟨(b, u, k'), ⟨hb, ⟨hu, (not_le.mp hU).le⟩, hk'⟩, he.symm⟩).trans
      (le_max_left _ _)

/-- The application on split `GL₂` from the eight named inputs. -/
theorem application_of (hC : CentralAverageStatement) (hP : ParabolicDescentStatement)
    (hD : DiagonalDescentStatement) (hCut : CutoffStatement) (hDesc : DescentStatement)
    (hPin : PinnedStatement) (hGeo : GeometryStatement) (hOsc : OscillationStatement) :
    ApplicationStatement := by
  have hBP : borel ≤ principal := hCut.1
  obtain ⟨hpinned, hne, -, hrefl, htw⟩ := hPin hC hP hD hCut hDesc
  obtain ⟨hprob, hdesc⟩ := hDesc hC hP hD hCut
  obtain ⟨hray, ⟨C₀, u₀, hC₀, hcov⟩, hgeo⟩ := hGeo hCut
  unfold ApplicationStatement
  intro Z H vol
  refine ⟨hpinned, hne, ?_⟩
  intro φ f t
  obtain ⟨hfc, hfs, hosc⟩ := hOsc hC φ
  -- support of the central average modulo the positive centre
  have hsupp : ∀ g, average f g ≠ 0 → ∃ z ∈ Z, z * g ∈ tsupport f := by
    intro g hg
    obtain ⟨-, -, hcent⟩ := hC (F := ℚ) (G := group)
      (isConnectedReductive_generalLinear ℚ (Fin 2)) (tsupport f) hfs.isCompact
    obtain ⟨-, -, hsup, -⟩ := hcent f hfc (subset_tsupport f)
    obtain ⟨z, c, hc, rfl⟩ := hsup g hg
    refine ⟨(z⁻¹ : Z).val, (z⁻¹ : Z).prop, ?_⟩
    simpa [← mul_assoc] using hc
  have key : ∀ θ : group ≅ group, θ = Iso.refl group ∨ θ = pinned →
      ∀ ω : Points →* Circle, Continuous ω → (∀ g ∈ principal, ω g = 1) →
        (∀ z ∈ Z, ω z = 1) →
        Measurable (twistedQuotientDiagonal θ ω f t) ∧
        (∀ x, twistedQuotientDiagonal θ ω f t (LeftCosetSpace.mk H x) =
          twistedDiagonal θ ω f t x) ∧
        (∃ B : ℝ, ∀ x, ‖twistedDiagonal θ ω f t x‖ ≤ B) ∧
        Integrable (twistedQuotientDiagonal θ ω f t) vol := by
    intro θ hθ ω hω hωΓ hωZ
    obtain ⟨-, -, hτsiegel, hker⟩ := htw θ hθ
    obtain ⟨hform, hdiag⟩ := hker ω hω hωΓ hωZ f hfc hfs
    obtain ⟨hpsum, ⟨-, hbdd, hinv⟩, hmeas, hdq⟩ := hdiag t
    -- height estimate on the Siegel family
    obtain ⟨⟨L, -, hL⟩, -⟩ := hgeo C₀ hC₀
    -- transport of the Siegel family by the twist
    obtain ⟨D₁, hD₁, hC₀D₁, hτD₁⟩ := hτsiegel C₀ hC₀
    -- radical representatives and the oscillation estimate
    obtain ⟨R, D₂, L₂, -, hD₂, hD₁D₂, hL₂, hRsurj, hRosc⟩ := hosc D₁ hD₁
    -- common support count
    obtain ⟨-, hcount⟩ := hgeo D₂ hD₂
    obtain ⟨M, hM0, hM⟩ := hcount (tsupport f) hfs.isCompact
    obtain ⟨-, -, hxy, -⟩ := hdesc f hfc hfs
    have hbound : ∃ B : ℝ, ∀ x, ‖twistedDiagonal θ ω f t x‖ ≤ B := by
      refine exists_bound_of_siegel _ H hbdd hinv hray C₀ u₀ hC₀ hcov
        (max M (L + |t| + 1)) (M * L₂) ?_
      intro u hu x hx
      have huM : M ≤ u := le_of_max_le_left hu
      have huL : L + |t| + 1 ≤ u := le_of_max_le_right hu
      have hu0 : 0 ≤ u := hM0.trans huM
      have hy1 : InSiegel D₁ u (AdelicGroupPoints.adelicPointsIso ℚ θ x) := hτD₁ u x hx
      have hx2 : InSiegel D₂ u x := (hx.mono hC₀D₁).mono hD₁D₂
      have hy2 : InSiegel D₂ u (AdelicGroupPoints.adelicPointsIso ℚ θ x) := hy1.mono hD₁D₂
      obtain ⟨T, hTcard, hTB, hT⟩ := hM u huM
      obtain ⟨hKsum, hSsum, hSint, hBK⟩ := hxy x (AdelicGroupPoints.adelicPointsIso ℚ θ x)
      have hdiff : ‖groupKernel f x (AdelicGroupPoints.adelicPointsIso ℚ θ x) -
          borelKernel f x (AdelicGroupPoints.adelicPointsIso ℚ θ x)‖ ≤
          T.card * (L₂ * Real.exp (-u)) := by
        rw [hBK]
        refine norm_sub_integral_le_of_finset hBP _ hprob (average f) x _ _ _ hKsum hSsum hSint
          R hRsurj T hTB (fun g hg => hT x _ hx2 hy2 g (hsupp _ hg))
          (fun n hn g hg => hT x _ hx2 (hRosc u hu0 _ hy1 n hn).1 g (hsupp _ hg)) _
          (fun n hn g => (hRosc u hu0 _ hy1 n hn).2 g)
      have hpd : parabolicDiagonal principal borel (cutoff t) (twistedBorelKernel θ ω f) x =
          twistedBorelKernel θ ω f x x := by
        refine eq_of_identity_coset principal borel _ _ x _ (fun r hr => hpsum r hr x) ?_ ?_
        · have h := (abs_le.mp (hL u x hx).1).1
          have ht := le_abs_self t
          simp only [cutoff]
          rw [ite_eq_left (by linarith)]
        · intro g hg
          have h := (hL u x hx).2 g hg
          have ht := neg_abs_le t
          simp only [cutoff]
          rw [ite_eq_right (by linarith)]
      simp only [twistedDiagonal]
      rw [hpd, (hform x x).1, (hform x x).2, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
      calc ‖groupKernel f x (AdelicGroupPoints.adelicPointsIso ℚ θ x) -
            borelKernel f x (AdelicGroupPoints.adelicPointsIso ℚ θ x)‖
          ≤ T.card * (L₂ * Real.exp (-u)) := hdiff
        _ ≤ (M * Real.exp u) * (L₂ * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_right hTcard (by positivity)
        _ = M * L₂ := by
          rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    obtain ⟨B, hB⟩ := hbound
    refine ⟨hmeas, hdq, ⟨B, hB⟩, ?_⟩
    have := RestrictionSplitCentre.canonicalMeasure_isFiniteMeasure
      (isConnectedReductive_generalLinear ℚ (Fin 2))
    exact Integrable.of_bound hmeas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun q => hB _)
  have hone := key (Iso.refl group) (Or.inl rfl) 1
    (show Continuous (fun _ : Points => (1 : Circle)) from continuous_const) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨(hrefl f t).2, ?_, key⟩
  rw [← (hrefl f t).2]
  exact hone.2.2.2

/-- Integrability after Borel subtraction on split `GL₂` over `ℚ`, for the
identity and the pinned involution, with the eight inputs discharged by their
proofs in the Library. -/
theorem application : ApplicationStatement :=
  application_of centralAverageStatement parabolicDescent diagonalDescent cutoffStatement
    descentStatement pinnedStatement geometryStatement oscillationStatement

end Langlands.TraceFormula.GeometricKernel.GLTwo

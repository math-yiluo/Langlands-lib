import Langlands.TraceFormula.Ordinary.ArchHecke
import Langlands.Analysis.CompactManifoldVectorIntegral
import Langlands.Representation.Archimedean.CompactSmoothApproximation
import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity
import Langlands.Representation.RealReductive.Induction
import Langlands.TraceFormula.Ordinary.ArchWeightApproximation

/-! # Density of the archimedean Hecke space in the compact central-character tests

A smooth test `f` is approximated by the two-sided averages
`g ↦ ∫∫ a(k) b(k') f(k⁻¹ g k') dk' dk` over the maximal compact subgroup `K`, with weights
`a` and `b` whose left translates span a finite-dimensional space.

* `mixed_avg`: a mixed derivative of an average of a jointly smooth family is the average of the
  mixed derivatives.
* `mem_closure_avg`: by `Arch.mem_closure_finite_kernelAverage`, such averages approximate the
  member at the identity in every mixed derivative simultaneously, hence in the smooth topology.
* `twoSided_types`: a two-sided average has finite two-sided `K`-translation span, since
  translating it translates the two weights (`twoSided_translate`).
* `twoSided_equivariant`, `twoSided_support`: the averages keep the central character and stay
  supported over `mkK * (C * mkK)` when `f` is supported over `C`, with `mkK` the image of `K`.
* `denseRange_archHeckeInclusion`: all approximants lie in one piece of the inductive limit,
  whose topology is induced from the smooth topology, and that piece maps continuously into the
  tests.
-/

noncomputable section

open TopologicalSpace Function MeasureTheory Filter Set Langlands.RealReductive
  Langlands.Analysis
open scoped Manifold ContDiff Topology Pointwise

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v

namespace ArchHeckeDensity

section Deriv

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
  [TopologicalSpace HP] {JP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P]
  [ChartedSpace HP P] [IsManifold JP 1 P]

/-- The time derivative at zero of a jointly smooth function is smooth in the remaining
variable. -/
theorem contMDiff_deriv_zero {Φ : P × ℝ → ℂ}
    (hΦ : ContMDiff (JP.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ Φ) :
    ContMDiff JP 𝓘(ℝ, ℂ) ∞ (fun p => deriv (fun t => Φ (p, t)) 0) := by
  intro p₀
  have hf : ContMDiffAt (JP.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (Function.uncurry fun (p : P) (t : ℝ) => Φ (p, t)) (p₀, (fun _ : P => (0 : ℝ)) p₀) :=
    hΦ (p₀, 0)
  have hd := hf.mfderiv (m := ∞) (fun (p : P) (t : ℝ) => Φ (p, t)) (fun _ : P => (0 : ℝ))
    contMDiffAt_const (by simp)
  simp only [mfderiv_eq_fderiv] at hd
  erw [inTangentCoordinates_model_space] at hd
  exact hd.clm_apply contMDiffAt_const

end Deriv

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

/-- A family of smooth functions on the group, indexed by the group, whose values are
jointly smooth in the point and the index. -/
def IsJointFamily (F : G → Arch.smooth R) : Prop :=
  ContMDiff ((I).prod I) 𝓘(ℝ, ℂ) ∞ (fun x : G × G => (F x.2).val x.1)

theorem smooth_mul_exp (X : R.lieAlgebra) :
    ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : G × ℝ => p.1 * R.exp (p.2 • X)) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => t • X) := contDiff_id.smul contDiff_const
  exact contMDiff_fst.mul (((Arch.smooth_exp R).comp h.contMDiff).comp contMDiff_snd)

theorem smooth_exp_mul (X : R.lieAlgebra) :
    ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : G × ℝ => R.exp (p.2 • X) * p.1) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => t • X) := contDiff_id.smul contDiff_const
  exact (((Arch.smooth_exp R).comp h.contMDiff).comp contMDiff_snd).mul contMDiff_fst

theorem isJointFamily_curve {q : G × ℝ → G} (hq : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ q)
    {F : G → Arch.smooth R} (hF : IsJointFamily R F) :
    ContMDiff ((I).prod I) 𝓘(ℝ, ℂ) ∞
      (fun x : G × G => deriv (fun t => (F x.2).val (q (x.1, t))) 0) := by
  have hΦ : ContMDiff (((I).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun y : (G × G) × ℝ => (F y.1.2).val (q (y.1.1, y.2))) :=
    hF.comp ((hq.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst))
  exact contMDiff_deriv_zero hΦ

theorem isJointFamily_left (X : R.lieAlgebra) {F : G → Arch.smooth R}
    (hF : IsJointFamily R F) : IsJointFamily R (fun n => Arch.left R X (F n)) :=
  isJointFamily_curve R (smooth_mul_exp R X) hF

theorem isJointFamily_right (X : R.lieAlgebra) {F : G → Arch.smooth R}
    (hF : IsJointFamily R F) : IsJointFamily R (fun n => Arch.right R X (F n)) :=
  isJointFamily_curve R (smooth_exp_mul R X) hF

theorem isJointFamily_mixed {F : G → Arch.smooth R} (hF : IsJointFamily R F)
    (p : Arch.Words R) : IsJointFamily R (fun n => Arch.mixed R p (F n)) := by
  obtain ⟨l, r⟩ := p
  have hr : IsJointFamily R
      (fun n => (r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id) (F n)) := by
    induction r with
    | nil => exact hF
    | cons Y r ih => exact isJointFamily_right R Y ih
  change IsJointFamily R (fun n => (l.foldr (fun X D => (Arch.left R X).comp D)
    (r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id)) (F n))
  induction l with
  | nil => exact hr
  | cons X l ih => exact isJointFamily_left R X ih

theorem isJointFamily_curveDeriv {q : G × ℝ → G} (hq : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ q)
    {F : G → Arch.smooth R} (hF : IsJointFamily R F) :
    IsJointFamily R (fun n => Arch.curveDeriv R q hq (F n)) :=
  isJointFamily_curve R hq hF

section Average

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The inclusion of the maximal compact subgroup as a continuous map. -/
def incl : C(R.maximalCompact, G) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The average of a family of functions against a weight on the maximal compact subgroup. -/
def avgFun (F : G → Arch.smooth R) (a : C(R.maximalCompact, ℂ)) (g : G) : ℂ :=
  ∫ k, a k • (F (k : G)).val g ∂R.maximalCompactHaar

theorem avgFun_mem {F : G → Arch.smooth R} (hF : IsJointFamily R F)
    (a : C(R.maximalCompact, ℂ)) : avgFun R F a ∈ Arch.smooth R :=
  CompactManifoldVectorIntegral.contMDiff_weightedIntegral R.maximalCompactHaar a (incl R) hF

/-- The average of a jointly smooth family, as a smooth function. -/
def avg {F : G → Arch.smooth R} (hF : IsJointFamily R F) (a : C(R.maximalCompact, ℂ)) :
    Arch.smooth R :=
  ⟨avgFun R F a, avgFun_mem R hF a⟩

/-- The average of a jointly smooth family, as a continuous function. -/
def avgC {F : G → Arch.smooth R} (hF : IsJointFamily R F) (a : C(R.maximalCompact, ℂ)) :
    C(G, ℂ) :=
  ⟨avgFun R F a, ((Arch.mem_smooth R).mp (avgFun_mem R hF a)).continuous⟩

theorem curveDeriv_avg {q : G × ℝ → G} (hq : ContMDiff ((I).prod 𝓘(ℝ, ℝ)) I ∞ q)
    {F : G → Arch.smooth R} (hF : IsJointFamily R F) (a : C(R.maximalCompact, ℂ)) :
    Arch.curveDeriv R q hq (avg R hF a) = avg R (isJointFamily_curveDeriv R hq hF) a := by
  apply Subtype.ext
  funext g
  let h : ℝ × G → ℂ := fun y => (F y.2).val (q (g, y.1))
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ h :=
    hF.comp ((hq.comp ((contMDiff_const (c := g)).prodMk contMDiff_fst)).prodMk contMDiff_snd)
  have key := CompactManifoldVectorIntegral.mfderiv_weightedIntegral_apply
    R.maximalCompactHaar a (incl R) hh (0 : ℝ) (1 : ℝ)
  simp only [mfderiv_eq_fderiv] at key
  exact key

theorem mixed_avg {F : G → Arch.smooth R} (hF : IsJointFamily R F)
    (a : C(R.maximalCompact, ℂ)) (p : Arch.Words R) :
    Arch.mixed R p (avg R hF a) = avg R (isJointFamily_mixed R hF p) a := by
  obtain ⟨l, r⟩ := p
  have hr : ∀ r : List R.lieAlgebra, ∃ h' : IsJointFamily R
      (fun n => (r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id) (F n)),
      (r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id) (avg R hF a) = avg R h' a := by
    intro r
    induction r with
    | nil => exact ⟨hF, rfl⟩
    | cons Y r ih =>
      obtain ⟨h', e⟩ := ih
      refine ⟨isJointFamily_right R Y h', ?_⟩
      change Arch.right R Y ((r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id)
        (avg R hF a)) = _
      rw [e]
      exact curveDeriv_avg R (smooth_exp_mul R Y) h' a
  obtain ⟨h', e⟩ := hr r
  have hl : ∀ l : List R.lieAlgebra, ∃ h'' : IsJointFamily R
      (fun n => (l.foldr (fun X D => (Arch.left R X).comp D)
        (r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id)) (F n)),
      (l.foldr (fun X D => (Arch.left R X).comp D)
        (r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id)) (avg R hF a) =
        avg R h'' a := by
    intro l
    induction l with
    | nil => exact ⟨h', e⟩
    | cons X l ih =>
      obtain ⟨h'', e'⟩ := ih
      refine ⟨isJointFamily_left R X h'', ?_⟩
      change Arch.left R X ((l.foldr (fun X D => (Arch.left R X).comp D)
        (r.foldr (fun X D => (Arch.right R X).comp D) LinearMap.id)) (avg R hF a)) = _
      rw [e']
      exact curveDeriv_avg R (smooth_mul_exp R X) h'' a
  obtain ⟨_, e'⟩ := hl l
  exact e'

theorem derivative_avg {F : G → Arch.smooth R} (hF : IsJointFamily R F)
    (a : C(R.maximalCompact, ℂ)) (p : Arch.Words R) :
    Arch.derivative R p (avg R hF a) = avgC R (isJointFamily_mixed R hF p) a :=
  ContinuousMap.ext fun g => congrArg (fun φ : Arch.smooth R => φ.val g) (mixed_avg R hF a p)

theorem integrable_weight {Φ : R.maximalCompact → ℂ} (hΦ : Continuous Φ) :
    Integrable Φ R.maximalCompactHaar :=
  hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The mixed derivatives of the members of a jointly smooth family, as continuous kernels on
the maximal compact subgroup times the group. -/
def derivKernel {F : G → Arch.smooth R} (hF : IsJointFamily R F) (p : Arch.Words R) :
    C(R.maximalCompact × G, ℂ) :=
  ⟨fun y => (Arch.mixed R p (F (y.1 : G))).val y.2,
    (isJointFamily_mixed R hF p).continuous.comp
      (continuous_snd.prodMk ((incl R).continuous.comp continuous_fst))⟩

/-- Averages of a jointly smooth family against weights with finite translation span
approximate the member at the identity in the smooth topology. -/
theorem mem_closure_avg {F : G → Arch.smooth R} (hF : IsJointFamily R F) :
    F 1 ∈ @closure _ (Arch.smoothTopology R) (avg R hF ''
      (CompactRepresentativeWeights.finiteWeights (K := R.maximalCompact) : Set C(R.maximalCompact, ℂ))) := by
  let : TopologicalSpace (Arch.smooth R) := Arch.smoothTopology R
  have : T2Space G := R.t2Space
  have hΦ : Topology.IsInducing (fun (φ : Arch.smooth R) (p : Arch.Words R) => Arch.derivative R p φ) :=
    inducing_iInf_to_pi fun p => Arch.derivative R p
  rw [hΦ.closure_eq_preimage_closure_image, mem_preimage, ← image_comp]
  have e1 : (fun p => Arch.derivative R p (F 1)) = fun p => (derivKernel R hF p).curry 1 :=
    funext fun p => ContinuousMap.ext fun g => rfl
  have e2 : (fun (φ : Arch.smooth R) (p : Arch.Words R) => Arch.derivative R p φ) ∘ avg R hF =
      fun a p => Arch.kernelAverage R.maximalCompactHaar (derivKernel R hF p) a := by
    funext a p
    change Arch.derivative R p (avg R hF a) = _
    rw [derivative_avg]
    rfl
  rw [e1, e2]
  exact Arch.mem_closure_finite_kernelAverage R.maximalCompactHaar (derivKernel R hF)

/-- The family of members `g ↦ Φ (g, n)` of a jointly smooth function `Φ`. -/
def jointFam {Φ : G × G → ℂ} (hΦ : ContMDiff ((I).prod I) 𝓘(ℝ, ℂ) ∞ Φ) (n : G) :
    Arch.smooth R :=
  ⟨fun g => Φ (g, n), hΦ.comp (contMDiff_id.prodMk contMDiff_const)⟩

theorem isJointFamily_jointFam {Φ : G × G → ℂ} (hΦ : ContMDiff ((I).prod I) 𝓘(ℝ, ℂ) ∞ Φ) :
    IsJointFamily R (jointFam R hΦ) :=
  hΦ

theorem smooth_right (φ : Arch.smooth R) :
    ContMDiff ((I).prod I) 𝓘(ℝ, ℂ) ∞ (fun x : G × G => φ.val (x.1 * x.2)) :=
  ((Arch.mem_smooth R).mp φ.2).comp (contMDiff_mul I ∞)

theorem smooth_left (φ : Arch.smooth R) :
    ContMDiff ((I).prod I) 𝓘(ℝ, ℂ) ∞ (fun x : G × G => φ.val (x.2⁻¹ * x.1)) :=
  ((Arch.mem_smooth R).mp φ.2).comp (contMDiff_snd.inv.mul contMDiff_fst)

/-- The right average `g ↦ ∫ b(k) φ(g k) dk` of a smooth function. -/
def rightAvg (φ : Arch.smooth R) (b : C(R.maximalCompact, ℂ)) : Arch.smooth R :=
  avg R (isJointFamily_jointFam R (smooth_right R φ)) b

/-- The left average `g ↦ ∫ a(k) φ(k⁻¹ g) dk` of a smooth function. -/
def leftAvg (φ : Arch.smooth R) (a : C(R.maximalCompact, ℂ)) : Arch.smooth R :=
  avg R (isJointFamily_jointFam R (smooth_left R φ)) a

/-- The two-sided average `g ↦ ∫∫ a(k) b(k') φ(k⁻¹ g k') dk' dk` of a smooth function. -/
def twoSided (φ : Arch.smooth R) (a b : C(R.maximalCompact, ℂ)) : Arch.smooth R :=
  leftAvg R (rightAvg R φ b) a

theorem twoSided_apply (φ : Arch.smooth R) (a b : C(R.maximalCompact, ℂ)) (x : G) :
    (twoSided R φ a b).val x = ∫ k, a k • ∫ k', b k' • φ.val ((k : G)⁻¹ * x * k')
      ∂R.maximalCompactHaar ∂R.maximalCompactHaar :=
  rfl

/-- A smooth function lies in the smooth closure of its two-sided averages against weights
with finite translation span. -/
theorem mem_closure_twoSided (φ : Arch.smooth R) :
    φ ∈ @closure _ (Arch.smoothTopology R) {ψ | ∃ a : C(R.maximalCompact, ℂ),
      a ∈ CompactRepresentativeWeights.finiteWeights ∧ ∃ b : C(R.maximalCompact, ℂ),
        b ∈ CompactRepresentativeWeights.finiteWeights ∧ ψ = twoSided R φ a b} := by
  let : TopologicalSpace (Arch.smooth R) := Arch.smoothTopology R
  have h1 := mem_closure_avg R (isJointFamily_jointFam R (smooth_right R φ))
  have e1 : jointFam R (smooth_right R φ) 1 = φ := Subtype.ext (funext fun g => by
    change φ.val (g * 1) = φ.val g
    rw [mul_one])
  rw [e1] at h1
  refine closure_minimal ?_ isClosed_closure h1
  rintro _ ⟨b, hb, rfl⟩
  have h2 := mem_closure_avg R (isJointFamily_jointFam R (smooth_left R (rightAvg R φ b)))
  have e2 : jointFam R (smooth_left R (rightAvg R φ b)) 1 = rightAvg R φ b :=
    Subtype.ext (funext fun g => by
      change (rightAvg R φ b).val ((1 : G)⁻¹ * g) = (rightAvg R φ b).val g
      rw [inv_one, one_mul])
  rw [e2] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, b, hb, rfl⟩

theorem continuous_member {F : G → Arch.smooth R} (hF : IsJointFamily R F) (g : G) :
    Continuous fun k : R.maximalCompact => (F (k : G)).val g :=
  hF.continuous.comp (continuous_const.prodMk continuous_subtype_val)

theorem avg_add {F : G → Arch.smooth R} (hF : IsJointFamily R F)
    (a₁ a₂ : C(R.maximalCompact, ℂ)) : avg R hF (a₁ + a₂) = avg R hF a₁ + avg R hF a₂ := by
  apply Subtype.ext
  funext g
  change ∫ k, (a₁ + a₂) k • (F (k : G)).val g ∂R.maximalCompactHaar =
    ∫ k, a₁ k • (F (k : G)).val g ∂R.maximalCompactHaar +
      ∫ k, a₂ k • (F (k : G)).val g ∂R.maximalCompactHaar
  simp only [ContinuousMap.add_apply, add_smul]
  exact integral_add (integrable_weight R (a₁.continuous.smul (continuous_member R hF g)))
    (integrable_weight R (a₂.continuous.smul (continuous_member R hF g)))

theorem avg_smul {F : G → Arch.smooth R} (hF : IsJointFamily R F) (c : ℂ)
    (a : C(R.maximalCompact, ℂ)) : avg R hF (c • a) = c • avg R hF a := by
  apply Subtype.ext
  funext g
  change ∫ k, (c • a) k • (F (k : G)).val g ∂R.maximalCompactHaar =
    c • ∫ k, a k • (F (k : G)).val g ∂R.maximalCompactHaar
  simp only [ContinuousMap.smul_apply, smul_assoc]
  exact integral_smul c _

theorem leftAvg_add (ψ₁ ψ₂ : Arch.smooth R) (a : C(R.maximalCompact, ℂ)) :
    leftAvg R (ψ₁ + ψ₂) a = leftAvg R ψ₁ a + leftAvg R ψ₂ a := by
  apply Subtype.ext
  funext x
  change ∫ k, a k • (ψ₁.val ((k : G)⁻¹ * x) + ψ₂.val ((k : G)⁻¹ * x)) ∂R.maximalCompactHaar =
    ∫ k, a k • ψ₁.val ((k : G)⁻¹ * x) ∂R.maximalCompactHaar +
      ∫ k, a k • ψ₂.val ((k : G)⁻¹ * x) ∂R.maximalCompactHaar
  simp only [smul_add]
  exact integral_add (integrable_weight R (a.continuous.smul
      (continuous_member R (isJointFamily_jointFam R (smooth_left R ψ₁)) x)))
    (integrable_weight R (a.continuous.smul
      (continuous_member R (isJointFamily_jointFam R (smooth_left R ψ₂)) x)))

theorem leftAvg_smul (c : ℂ) (ψ : Arch.smooth R) (a : C(R.maximalCompact, ℂ)) :
    leftAvg R (c • ψ) a = c • leftAvg R ψ a := by
  apply Subtype.ext
  funext x
  change ∫ k, a k • (c • ψ.val ((k : G)⁻¹ * x)) ∂R.maximalCompactHaar =
    c • ∫ k, a k • ψ.val ((k : G)⁻¹ * x) ∂R.maximalCompactHaar
  simp only [smul_comm (a _) c]
  exact integral_smul c _

/-- The two-sided averages of a smooth function, bilinear in the two weights. -/
def twoSidedBilin (φ : Arch.smooth R) :
    C(R.maximalCompact, ℂ) →ₗ[ℂ] C(R.maximalCompact, ℂ) →ₗ[ℂ] (G → ℂ) :=
  LinearMap.mk₂ ℂ (fun a b => (twoSided R φ a b).val)
    (fun a₁ a₂ b => congrArg Subtype.val
      (avg_add R (isJointFamily_jointFam R (smooth_left R (rightAvg R φ b))) a₁ a₂))
    (fun c a b => congrArg Subtype.val
      (avg_smul R (isJointFamily_jointFam R (smooth_left R (rightAvg R φ b))) c a))
    (fun a b₁ b₂ => by
      change (leftAvg R (rightAvg R φ (b₁ + b₂)) a).val = _
      rw [show rightAvg R φ (b₁ + b₂) = rightAvg R φ b₁ + rightAvg R φ b₂ from
        avg_add R _ b₁ b₂, leftAvg_add]
      rfl)
    (fun c a b => by
      change (leftAvg R (rightAvg R φ (c • b)) a).val = _
      rw [show rightAvg R φ (c • b) = c • rightAvg R φ b from avg_smul R _ c b, leftAvg_smul]
      rfl)

theorem twoSidedBilin_apply (φ : Arch.smooth R) (a b : C(R.maximalCompact, ℂ)) :
    twoSidedBilin R φ a b = (twoSided R φ a b).val :=
  rfl

/-- Two-sided translation of a two-sided average translates the weights. -/
theorem twoSided_translate (φ : Arch.smooth R) (a b : C(R.maximalCompact, ℂ))
    (p : R.maximalCompact × R.maximalCompact) (x : G) :
    (twoSided R φ a b).val ((p.1 : G) * x * p.2) =
      (twoSided R φ (CompactRepresentativeWeights.leftRegular p.1⁻¹ a)
        (CompactRepresentativeWeights.leftRegular p.2 b)).val x := by
  have hin : ∀ y : G, ∫ k', b k' • φ.val (y * p.2 * k') ∂R.maximalCompactHaar =
      ∫ k', b (p.2⁻¹ * k') • φ.val (y * k') ∂R.maximalCompactHaar := by
    intro y
    calc ∫ k', b k' • φ.val (y * p.2 * k') ∂R.maximalCompactHaar
        = ∫ k', b (p.2⁻¹ * k') • φ.val (y * p.2 * ((p.2⁻¹ * k' : R.maximalCompact) : G))
            ∂R.maximalCompactHaar :=
          (integral_mul_left_eq_self (fun k' => b k' • φ.val (y * p.2 * k')) p.2⁻¹).symm
      _ = ∫ k', b (p.2⁻¹ * k') • φ.val (y * k') ∂R.maximalCompactHaar := by
          congr 1
          funext k'
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]
  rw [twoSided_apply, twoSided_apply]
  simp only [CompactRepresentativeWeights.leftRegular_apply, inv_inv]
  calc ∫ k, a k • ∫ k', b k' • φ.val ((k : G)⁻¹ * ((p.1 : G) * x * p.2) * k')
        ∂R.maximalCompactHaar ∂R.maximalCompactHaar
      = ∫ k, a k • ∫ k', b k' • φ.val ((k : G)⁻¹ * p.1 * x * p.2 * k')
          ∂R.maximalCompactHaar ∂R.maximalCompactHaar := by
        simp only [mul_assoc]
    _ = ∫ k, a k • ∫ k', b (p.2⁻¹ * k') • φ.val ((k : G)⁻¹ * p.1 * x * k')
          ∂R.maximalCompactHaar ∂R.maximalCompactHaar := by
        congr 1
        funext k
        rw [hin]
    _ = ∫ k, a (p.1 * k) • ∫ k', b (p.2⁻¹ * k') •
          φ.val (((p.1 * k : R.maximalCompact) : G)⁻¹ * p.1 * x * k')
          ∂R.maximalCompactHaar ∂R.maximalCompactHaar :=
        (integral_mul_left_eq_self (fun k => a k • ∫ k', b (p.2⁻¹ * k') •
          φ.val ((k : G)⁻¹ * p.1 * x * k') ∂R.maximalCompactHaar) p.1).symm
    _ = _ := by
        congr 1
        funext k
        simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Two-sided averages against weights with finite translation span have finite two-sided
translation span. -/
theorem twoSided_types (φ : Arch.smooth R) {a b : C(R.maximalCompact, ℂ)}
    (ha : a ∈ CompactRepresentativeWeights.finiteWeights)
    (hb : b ∈ CompactRepresentativeWeights.finiteWeights) :
    ∃ W : Submodule ℂ (G → ℂ), W.FG ∧ ∀ p : R.maximalCompact × R.maximalCompact,
      (fun x => (twoSided R φ a b).val ((p.1 : G) * x * (p.2 : G))) ∈ W := by
  refine ⟨Submodule.map₂ (twoSidedBilin R φ)
      (FiniteVectors.orbitSpan CompactRepresentativeWeights.leftRegular a)
      (FiniteVectors.orbitSpan CompactRepresentativeWeights.leftRegular b),
    Submodule.FG.map₂ _
      (Module.Finite.iff_fg.mp ((CompactRepresentativeWeights.mem_finiteWeights a).mp ha))
      (Module.Finite.iff_fg.mp ((CompactRepresentativeWeights.mem_finiteWeights b).mp hb)),
    fun p => ?_⟩
  have e : (fun x => (twoSided R φ a b).val ((p.1 : G) * x * (p.2 : G))) =
      twoSidedBilin R φ (CompactRepresentativeWeights.leftRegular p.1⁻¹ a)
        (CompactRepresentativeWeights.leftRegular p.2 b) :=
    funext fun x => by rw [twoSidedBilin_apply]; exact twoSided_translate R φ a b p x
  rw [e]
  exact Submodule.apply_mem_map₂ _ (FiniteVectors.action_mem_orbitSpan _ _ _)
    (FiniteVectors.action_mem_orbitSpan _ _ _)

/-- Two-sided averages over the maximal compact subgroup preserve a central character. -/
theorem twoSided_equivariant {Z : Subgroup G} {ζ : Z →* Circle} (hz : Z ≤ Subgroup.center G)
    (φ : Arch.smooth R) (hφ : φ.val ∈ equivariantSpace Z ζ) (a b : C(R.maximalCompact, ℂ)) :
    (twoSided R φ a b).val ∈ equivariantSpace Z ζ := by
  have hφ' : ∀ (z : Z) (y : G), φ.val (z.val * y) = (ζ z : ℂ)⁻¹ * φ.val y := hφ
  intro z x
  have hcen : ∀ g : G, g * z = z * g := Subgroup.mem_center_iff.mp (hz z.2)
  have e : ∀ k k' : R.maximalCompact, φ.val ((k : G)⁻¹ * (z.val * x) * k') =
      (ζ z : ℂ)⁻¹ * φ.val ((k : G)⁻¹ * x * k') := by
    intro k k'
    rw [← hφ' z]
    simp only [← mul_assoc, hcen ((k : G)⁻¹)]
  simp only [twoSided_apply, e, smul_eq_mul, mul_left_comm _ ((ζ z : ℂ)⁻¹), integral_const_mul]

/-- Two-sided averages over the maximal compact subgroup stay supported over the double
translate of a set of cosets by the image of the maximal compact subgroup. -/
theorem twoSided_support {Z : Subgroup G} [Z.Normal] (φ : Arch.smooth R) {C : Set (G ⧸ Z)}
    (hφ : ∀ x, φ.val x ≠ 0 → (QuotientGroup.mk x : G ⧸ Z) ∈ C) (a b : C(R.maximalCompact, ℂ))
    (x : G) (hx : (twoSided R φ a b).val x ≠ 0) :
    (QuotientGroup.mk x : G ⧸ Z) ∈ (QuotientGroup.mk '' (R.maximalCompact : Set G)) *
      (C * (QuotientGroup.mk '' (R.maximalCompact : Set G))) := by
  by_contra hx'
  apply hx
  have h0 : ∀ k k' : R.maximalCompact, φ.val ((k : G)⁻¹ * x * k') = 0 := by
    intro k k'
    by_contra hne
    apply hx'
    have hm := hφ _ hne
    have e : x = (k : G) * (((k : G)⁻¹ * x * k') * ((k' : G)⁻¹)) := by group
    rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
    exact Set.mul_mem_mul ⟨k, k.2, rfl⟩ (Set.mul_mem_mul hm ⟨(k' : G)⁻¹, inv_mem k'.2, rfl⟩)
  simp only [twoSided_apply, h0, smul_zero, integral_zero]

/-- The archimedean Hecke space is dense in the smooth tests compact modulo the center. -/
theorem denseRange_archHeckeInclusion (Z : Subgroup G) (ζ : Z →* Circle)
    (hz : Z ≤ Subgroup.center G) : DenseRange (archHeckeInclusion R Z ζ) := by
  have : Z.Normal := Subgroup.normal_of_le_center hz
  intro f
  have hf : (f : G → ℂ) ∈ archCompactFunctions R Z ζ := TestModel.mem f
  obtain ⟨hs, he, C, hC, hsupp⟩ := hf
  let φ : Arch.smooth R := ⟨f, hs⟩
  let mkK : Set (G ⧸ Z) := QuotientGroup.mk '' (R.maximalCompact : Set G)
  have hK : IsCompact mkK := R.isMaximalCompact.1.image QuotientGroup.continuous_mk
  have h1 : (1 : G ⧸ Z) ∈ mkK := ⟨1, one_mem _, rfl⟩
  let D : Compacts (G ⧸ Z) := ⟨mkK * (C * mkK), hK.mul (hC.mul hK)⟩
  let N := archCompactFunctions R Z ζ ⊓ supportedOver Z D
  have hN : N ≤ Arch.smooth R := fun _ hg => hg.1.1
  let tS : TopologicalSpace (Arch.smooth R) := Arch.smoothTopology R
  let tN : TopologicalSpace N := Arch.pieceTopology R N hN
  let i : N →ₗ[ℂ] archCompactFunctions R Z ζ := Submodule.inclusion inf_le_left
  have hi : coinduced i tN ≤ (archCompact R Z ζ).topology :=
    le_trans (le_iSup_of_le D le_rfl) (archCompact R Z ζ).final_le
  have hc : Continuous[tN, (archCompact R Z ζ).topology]
      (fun n : N => (i n : (archCompact R Z ζ).Tests)) :=
    continuous_iff_coinduced_le.mpr hi
  have hmem : ∀ a b : C(R.maximalCompact, ℂ), (twoSided R φ a b).val ∈ N := fun a b =>
    ⟨⟨(twoSided R φ a b).2, twoSided_equivariant R hz φ he a b,
      _, hK.mul (hC.mul hK), twoSided_support R φ hsupp a b⟩,
      fun x hx => by
        by_contra h
        exact hx (twoSided_support R φ hsupp a b x h)⟩
  have hfN : (f : G → ℂ) ∈ N := ⟨TestModel.mem f, fun x hx => by
    by_contra h
    have hx' : (QuotientGroup.mk x : G ⧸ Z) ∈ mkK * (C * mkK) := by
      simpa only [one_mul, mul_one] using Set.mul_mem_mul h1 (Set.mul_mem_mul (hsupp x h) h1)
    exact hx hx'⟩
  let S : Set N := {n | ∃ a : C(R.maximalCompact, ℂ),
    a ∈ CompactRepresentativeWeights.finiteWeights ∧ ∃ b : C(R.maximalCompact, ℂ),
      b ∈ CompactRepresentativeWeights.finiteWeights ∧ (n : G → ℂ) = (twoSided R φ a b).val}
  have hj : @Topology.IsInducing N (Arch.smooth R) tN tS (Submodule.inclusion hN) := ⟨rfl⟩
  have hfS : (⟨f, hfN⟩ : N) ∈ closure[tN] S := by
    rw [hj.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono ?_
      (show Submodule.inclusion hN ⟨f, hfN⟩ ∈ closure[tS] _ from mem_closure_twoSided R φ)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨(twoSided R φ a b).val, hmem a b⟩, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  have hmaps : MapsTo (fun n : N => (i n : (archCompact R Z ζ).Tests)) S
      (range (archHeckeInclusion R Z ζ)) := by
    rintro n ⟨a, ha, b, hb, hn⟩
    have hH : (n : G → ℂ) ∈ archHeckeFunctions R Z ζ := by
      refine ⟨n.2.1, (archTypes_iff R _).mpr ?_⟩
      rw [hn]
      exact twoSided_types R φ ha hb
    exact ⟨(archHecke R Z ζ).test n hH, TestModel.ext fun x => rfl⟩
  exact map_mem_closure hc hfS hmaps

end Average

end ArchHeckeDensity

/-- Two-sided `K`-finite tests are dense in the smooth tests compact modulo the center with a
prescribed central character. -/
theorem archHeckeDensity : ArchHeckeDensityStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R Z ζ hz _ _
  exact ArchHeckeDensity.denseRange_archHeckeInclusion R Z ζ hz

end Langlands.TraceFormula.Ordinary

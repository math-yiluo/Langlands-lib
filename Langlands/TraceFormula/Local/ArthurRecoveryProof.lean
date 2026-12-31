import Langlands.TraceFormula.Local.ArthurRecoveryStatement
import Langlands.TraceFormula.Local.ArthurApproachProof
import Langlands.Stabilization.Local.Weighted.Expansions.InversionProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Recovery of the equisingular integral by dominated convergence -/

noncomputable section
set_option autoImplicit false

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

namespace ArthurRecovery

open Stabilization.Local.Weighted.Expansions.CorrectionMatrix

/-- On the roots of a Levi face, the constant family contributes only when the
split component is all of `a`. -/
theorem leviCorrection_const_one {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a L : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a) :
    leviCorrection R a L (fun _ _ => 1) = if L = a then 1 else 0 := by
  obtain ⟨x, hx, rfl⟩ := (mem_leviSpaces_iff_exists_point hR ha).mp hL
  have hQ : posSet R x ∈ faces R a := mem_faces_iff.mpr ⟨x, hx, rfl⟩
  have hu := face_roots hR hQ
  rw [faceSpace_posSet_eq hR ha hx] at hu
  have hc : centralSpace (leviRoots R (posSet R x)) = leviSpaceOf R x := by
    rw [leviRoots_posSet_eq_filter hR x]
    rfl
  rw [leviCorrection, ← hu, constant_number (isRootSet_leviRoots hR hQ)
    (isLeviSpace_leviRoots_of_mem_faces hR ha hQ), hc]
  simp only [eq_comm (a := a)]

private theorem weighted_mk {A : Type*} [Group A] (B : TwistedSpace A A) (p : A)
    {H : Subgroup A} (h : H ≤ B.centralizer p) (ω : A →* ℂˣ) (f : A → ℂ) (x : A) :
    weightedOrbit B p h ω f (Quotient.mk _ x) =
      if H ≤ ω.ker then (ω x : ℂ) * f (B.conj x p) else 0 := by
  by_cases hw : H ≤ ω.ker
  · rw [weightedOrbit, dite_eq_left hw, ite_eq_left hw]
    rfl
  · rw [weightedOrbit, dite_eq_right hw, ite_eq_right hw]
    rfl

private theorem continuous_conj_comp {A Y : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [TopologicalSpace Y] {B : TwistedSpace A A} (hB : B.IsTopological)
    {x y : Y → A} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => B.conj (x t) (y t)) :=
  (ParabolicChart.continuous_conj B hB).comp (hx.prodMk hy)

private theorem integral_congr {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {H K : Subgroup A} (h : H = K) {dg : Measure A}
    (m : OrbitMeasure dg K) (f : LeftQuotient K → ℂ) (g : LeftQuotient H → ℂ)
    (he : ∀ x : A, f (Quotient.mk _ x) = g (Quotient.mk _ x)) :
    (∫ q, f q ∂m.ν) = ∫ q, g q ∂(show OrbitMeasure dg H from h ▸ m).ν := by
  subst H
  have : f = g := funext fun q => Quotient.inductionOn q he
  rw [this]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
  {T : Type} [Fintype T] (X : ArthurData θ τ R a T)
  {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a)
  (C : PointCentralizer τ p) (B : PointCentralizer θ (X.A.point p))
  (hs : X.A.EquisingularAt B) (h : neutralPoints B.i = X.stabilizer C)
  (ω : rationalPoints G →* ℂˣ) {dg : Measure (rationalPoints G)}
  (m : OrbitMeasure dg (X.stabilizer C)) (f : SchwartzBruhat (rationalPoints G))

omit [LocallyOfFiniteType M.X.hom] in
/-- With no correction roots the sum has just the original Levi term. -/
theorem single (hQ : Q.roots = ∅) (L₀ : leviSpaces R a) (h₀ : L₀.val = a) (t : Torus F T) :
    X.arthurSum J Q C m ω f t = X.perturbedJ J C m ω f t L₀ := by
  have hr : X.arthurFamily Q t = fun _ _ => 1 := by
    funext S Λ
    simp [ArthurData.arthurFamily, arthurCorrectionFamily, hQ, indivisibleRoots]
  have hc (L : leviSpaces R a) : leviCorrection R a L.val (X.arthurFamily Q t) =
      if L = L₀ then 1 else 0 := by
    rw [hr, leviCorrection_const_one X.A.roots X.A.flat L.property]
    congr 1
    exact propext ⟨fun e => Subtype.ext (e.trans h₀.symm),
      fun e => (congrArg Subtype.val e).trans h₀⟩
  unfold ArthurData.arthurSum
  rw [Finset.sum_eq_single L₀]
  · simp [hc]
  · intro L _ hL
    simp [hc, hL]
  · exact fun he => (he (Finset.mem_univ _)).elim

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- At one the transport of the quotient measure identifies the two integrals. -/
theorem integral_one (L₀ : leviSpaces R a) (h₀ : L₀.val = a) :
    (∫ q, X.density ω C f 1 L₀ q ∂m.ν) =
      ∫ q, X.A.centralizerDensity volume B hs ω f q
        ∂(show OrbitMeasure dg (neutralPoints B.i) from h ▸ m).ν := by
  apply integral_congr h
  intro x
  unfold ArthurData.density ParabolicHeights.centralizerDensity
  rw [weighted_mk, weighted_mk, map_one, one_mul]
  have hw : X.stabilizer C ≤ ω.ker ↔ neutralPoints B.i ≤ ω.ker := by rw [h]
  rw [hw]
  have he : X.quotientWeight C L₀ (Quotient.mk _ x) =
      X.A.centralizerWeight volume B hs (Quotient.mk _ x) := by
    change X.weight L₀ x = arthurWeight volume (fun i => -X.A.height i x)
    simp [ArthurData.weight, h₀]
  rw [he]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom] in
private theorem measurable_density (hω : Continuous (fun g => (ω g : ℂ)))
    (t : Torus F T) (L : leviSpaces R a) (hL : Measurable (X.quotientWeight C L)) :
    Measurable (X.density ω C f t L) := by
  have hc : Continuous (fun x => (rationalTwist θ).conj x (X.A.point (X.cen t * p))) :=
    continuous_conj_comp (X.A.parabolic X.A.base).chart.ambient continuous_id continuous_const
  have hw : Continuous (weightedOrbit (rationalTwist θ) (X.A.point (X.cen t * p))
      (X.perturbation_le C t) ω f) := by
    unfold weightedOrbit
    split_ifs
    · exact Continuous.quotient_lift (hω.mul (f.continuous.comp hc)) _
    · exact continuous_const
  exact hw.measurable.mul (Complex.measurable_ofReal.comp hL)

omit [IsAffineHom G.X.hom] in
private theorem continuous_density_apply (L : leviSpaces R a) (q : LeftQuotient (X.stabilizer C)) :
    Continuous (fun t => X.density ω C f t L q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [ArthurData.density, weighted_mk]
    by_cases hk : X.stabilizer C ≤ ω.ker
    · simp only [hk, ite_true]
      have hp : Continuous (fun t => X.A.point (X.cen t * p)) :=
        (X.A.parabolic X.A.base).chart.continuous_j.comp (X.continuous_cen.mul continuous_const)
      have hc : Continuous (fun t => (rationalTwist θ).conj x (X.A.point (X.cen t * p))) :=
        continuous_conj_comp (X.A.parabolic X.A.base).chart.ambient continuous_const hp
      exact (continuous_const.mul (f.continuous.comp hc)).mul continuous_const
    · simp only [hk, ite_false, zero_mul]
      exact continuous_const

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem norm_density_le {A : ℝ} (hA : ∀ y, ‖f y‖ ≤ A)
    {Φ : LeftQuotient (X.stabilizer C) → ℝ} (hΦ : ∀ q, 0 ≤ Φ q)
    (t : Torus F T) (L : leviSpaces R a)
    (hb : ∀ x, (rationalTwist θ).conj x (X.A.point (X.cen t * p)) ∈ tsupport f →
      ‖(ω x : ℂ)‖ * |X.weight L x| ≤ Φ (leftQuotientMap _ x))
    (q : LeftQuotient (X.stabilizer C)) : ‖X.density ω C f t L q‖ ≤ A * Φ q := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 1)
  induction q using Quotient.inductionOn with
  | h x =>
    rw [ArthurData.density, weighted_mk]
    split_ifs
    · change ‖(ω x : ℂ) * f ((rationalTwist θ).conj x (X.A.point (X.cen t * p))) *
        (X.weight L x : ℂ)‖ ≤ A * Φ (Quotient.mk _ x)
      by_cases hs : (rationalTwist θ).conj x (X.A.point (X.cen t * p)) ∈ tsupport f
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖(ω x : ℂ)‖,
          mul_assoc]
        exact mul_le_mul (hA _) (hb x hs) (by positivity) hA0
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg hA0 (hΦ _)
    · rw [zero_mul, norm_zero]
      exact mul_nonneg hA0 (hΦ _)

omit [IsAffineHom G.X.hom] in
/-- For any one Levi weight, domination on the support of the test suffices for
convergence of the integrals on the fixed quotient. -/
theorem tendsto_integral (L : leviSpaces R a) (hω : Continuous (fun g => (ω g : ℂ)))
    (hL : Measurable (X.quotientWeight C L)) (hdom : X.PerturbedDomination ω C m.ν) :
    Tendsto (fun t => ∫ q, X.density ω C f t L q ∂m.ν)
      (𝓝[offRootWalls R a F X.χ] (1 : Torus F T)) (𝓝 (∫ q, X.density ω C f 1 L q ∂m.ν)) := by
  have : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  obtain ⟨A, hA⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  obtain ⟨Φ, hΦ, hi, hb⟩ := hdom (tsupport f) f.hasCompactSupport
  refine tendsto_integral_filter_of_dominated_convergence (fun q => A * Φ q)
    (Eventually.of_forall fun t => (measurable_density X C ω f hω t L hL).aestronglyMeasurable)
    ?_ (hi.const_mul A) (Eventually.of_forall fun q => ?_)
  · filter_upwards [hb] with t ht
    exact Eventually.of_forall (norm_density_le X C ω f hA hΦ t L (ht L))
  · exact ((continuous_density_apply X C ω f L q).tendsto 1).mono_left nhdsWithin_le_nhds

end ArthurRecovery

open ArthurRecovery

/-- The perturbation sum with empty correction roots recovers the equisingular integral. -/
theorem arthurRecovery : ArthurRecoveryStatement.{u,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ θ τ E _ _ _ _ _ R a T _ X p J Q C B hs h ω hQ
  let L₀ : leviSpaces R a := ⟨a, self_mem_leviSpaces X.A.roots X.A.flat⟩
  constructor
  · intro dg _ m f
    refine ⟨⟨L₀, rfl, single X J Q C ω m f hQ L₀ rfl⟩, ?_⟩
    rw [single X J Q C ω m f hQ L₀ rfl, ArthurData.perturbedJ,
      integral_one X C B hs h ω m f L₀ rfl, map_one, one_mul]
    rfl
  · intro hχ hω hm hd dg _ m hdom f
    have := arthurApproach (F := F) R a X.χ hχ
    have hi := ArthurRecovery.tendsto_integral X C ω m f L₀ hω (hm L₀) hdom
    rw [integral_one X C B hs h ω m f L₀ rfl] at hi
    have ht : Tendsto (X.arthurSum J Q C m ω f) (𝓝[offRootWalls R a F X.χ] (1 : Torus F T))
        (𝓝 (X.A.equisingularJ volume J B hs (h ▸ m) ω f)) := by
      rw [show X.arthurSum J Q C m ω f = fun t => X.perturbedJ J C m ω f t L₀ from
        funext (single X J Q C ω m f hQ L₀ rfl)]
      exact hd.mul hi
    exact ⟨ht, ht.limUnder_eq⟩

end Langlands.TraceFormula.Local

import Langlands.TraceFormula.GeometricKernel.FixedConvergence
import Langlands.TraceFormula.GeometricKernel.BoundednessProof
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.TraceFormula.GeometricKernel.ClassFinitenessProof
import Langlands.TraceFormula.GeometricKernel.ClassStabilityProof
import Langlands.TraceFormula.GeometricKernel.CutoffBoundsProof
import Langlands.TraceFormula.GeometricKernel.DescentProof
import Langlands.TraceFormula.GeometricKernel.DiagonalProof
import Langlands.TraceFormula.GeometricKernel.ExpansionProof
import Langlands.TraceFormula.GeometricKernel.JordanProof
import Langlands.TraceFormula.GeometricKernel.KernelGrowthProof
import Langlands.TraceFormula.GeometricKernel.OrbitPairingProof
import Langlands.TraceFormula.GeometricKernel.RadicalDecayProof
import Langlands.TraceFormula.GeometricKernel.RelativeDecayProof
import Langlands.TraceFormula.GeometricKernel.SiegelSupportProof
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.TraceFormula.TwistedParabolic.CutoffProof
import Langlands.Global.AdelicCanonicalProbabilityMeasure

/-! # Convergence and integrated linearity for fixed Siegel data -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

namespace FixedConvergence

section Combination

variable {R X : Type*} (u : Finset R) (a : R → ℂ)

private theorem mul_combination (c v : ℂ) (w : R → ℂ)
    (e : v = ∑ j ∈ u, a j * w j) : c * v = ∑ j ∈ u, a j * (c * w j) := by
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem sum_combination [Fintype X] (f : X → ℂ) (g : R → X → ℂ)
    (e : ∀ x, f x = ∑ j ∈ u, a j * g j x) :
    (∑ x, f x) = ∑ j ∈ u, a j * ∑ x, g j x := by
  rw [funext e, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

private theorem tsum_combination (f : X → ℂ) (g : R → X → ℂ)
    (hg : ∀ j ∈ u, Summable (g j)) (e : ∀ x, f x = ∑ j ∈ u, a j * g j x) :
    (∑' x, f x) = ∑ j ∈ u, a j * ∑' x, g j x := by
  rw [funext e]
  exact (hasSum_sum (s := u) fun j hj => (hg j hj).hasSum.mul_left (a j)).tsum_eq

private theorem integral_combination [MeasurableSpace X] {m : Measure X}
    (f : X → ℂ) (g : R → X → ℂ) (hg : ∀ j ∈ u, Integrable (g j) m)
    (e : ∀ x, f x = ∑ j ∈ u, a j * g j x) :
    (∫ x, f x ∂m) = ∑ j ∈ u, a j * ∫ x, g j x ∂m := by
  rw [funext e, integral_finsetSum u fun j hj => (hg j hj).const_mul (a j)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

/-- A relation between masked rational terms passes to the radical integral.
Only the family on the right needs summability and integrability hypotheses. -/
private theorem parabolic_combination {A : Type*} [Group A] [MeasurableSpace A]
    (P N : Subgroup A) (Λ : Subgroup N) (dq : Measure (LeftCosetSpace Λ))
    (τ : A ≃* A) (ω : A →* Circle) (x : A) (f : A → ℂ) (s : Set A)
    (g : R → A → ℂ) (t : R → Set A)
    (hP : ∀ j ∈ u, ∀ n : N, Summable (fun d : P => (t j).indicator
      (fun p => (ω x : ℂ) * g j (x⁻¹ * p * τ (n.val * x))) d.val))
    (hQ : ∀ j ∈ u, Integrable (quotientSum P N Λ τ ω (g j) (t j) x x) dq)
    (e : ∀ (n : N) (d : P),
      s.indicator (fun p => (ω x : ℂ) * f (x⁻¹ * p * τ (n.val * x))) d.val =
      ∑ j ∈ u, a j * (t j).indicator (fun p => (ω x : ℂ) * g j (x⁻¹ * p * τ (n.val * x))) d.val) :
    parabolicKernel P N Λ dq τ ω f s x x =
      ∑ j ∈ u, a j * parabolicKernel P N Λ dq τ ω (g j) (t j) x x := by
  refine integral_combination u a _ (fun j => quotientSum P N Λ τ ω (g j) (t j) x x) hQ ?_
  intro q
  exact tsum_combination u a _ _ (fun j hj => hP j hj q.out) (e q.out)

/-- Propagate a finite combination through the cutoff and the signed sum. -/
private theorem modified_combination {A B : Type*} [Group A] [Fintype B]
    (Γ : Subgroup A) (P : B → Subgroup A) (dim : B → ℕ) (cut : B → A → ℂ)
    (K : B → A → A → ℂ) (L : R → B → A → A → ℂ) (x : A)
    (hc : ∀ j ∈ u, ∀ i, Summable (fun c : LeftCosetSpace ((P i).subgroupOf Γ) =>
      let y := (c.out : Γ).val * x
      cut i y * L j i y y))
    (e : ∀ i y, K i y y = ∑ j ∈ u, a j * L j i y y) :
    modifiedDiagonal Γ P dim cut K x = ∑ j ∈ u, a j * modifiedDiagonal Γ P dim cut (L j) x := by
  unfold modifiedDiagonal
  refine sum_combination u a _ (fun j i => (-1 : ℂ) ^ dim i *
    parabolicDiagonal Γ (P i) (cut i) (L j i) x) ?_
  intro i
  refine mul_combination u a _ _ (fun j => parabolicDiagonal Γ (P i) (cut i) (L j i) x) ?_
  refine tsum_combination u a _ (fun j (c : LeftCosetSpace ((P i).subgroupOf Γ)) =>
    let y := (c.out : Γ).val * x
    cut i y * L j i y y) (fun j hj => hc j hj i) ?_
  intro c
  exact mul_combination u a _ _ _ (e i ((c.out : Γ).val * x))

end Combination

private theorem class_sums {R X : Type*} [MeasurableSpace X] {m : Measure X}
    (u : Finset R) (k : X → ℂ) (ko : R → X → ℂ)
    (hi : ∀ r, Integrable (ko r) m) (hz : ∀ r ∉ u, ko r = 0)
    (he : ∀ x, k x = ∑ r ∈ u, ko r x) :
    (∀ x, HasSum (fun r => ko r x) (k x)) ∧
    Summable (fun r => ∫ x, ‖ko r x‖ ∂m) ∧
    HasSum (fun r => ∫ x, ko r x ∂m) (∫ x, k x ∂m) ∧
    (∑ r ∈ u, ∫ x, ko r x ∂m) = ∫ x, k x ∂m := by
  have hi' : (∫ x, k x ∂m) = ∑ r ∈ u, ∫ x, ko r x ∂m := by
    rw [funext he]
    exact integral_finsetSum u fun r _ => hi r
  refine ⟨fun x => ?_, ?_, ?_, hi'.symm⟩
  · rw [he]
    exact hasSum_sum_of_ne_finset_zero (s := u) fun r hr => congrFun (hz r hr) x
  · refine (hasSum_sum_of_ne_finset_zero (s := u) (f := fun r => ∫ x, ‖ko r x‖ ∂m) ?_).summable
    intro r hr
    simp [hz r hr]
  · rw [hi']
    exact hasSum_sum_of_ne_finset_zero (s := u) fun r hr => by simp [hz r hr]

private theorem partition {R X : Type*} (u : Finset R) (s : R → Set X) (w : X → ℂ) (d : X)
    (hd : ∃! r, d ∈ s r) (hu : w d ≠ 0 → ∀ r, d ∈ s r → r ∈ u) :
    (∀ r ∉ u, (s r).indicator w d = 0) ∧
    Set.univ.indicator w d = ∑ r ∈ u, (s r).indicator w d := by
  have hz (r) (hr : r ∉ u) : (s r).indicator w d = 0 := by
    by_cases h : d ∈ s r
    · rw [Set.indicator_of_mem h]
      exact Classical.byContradiction fun hn => hr (hu hn r h)
    · exact Set.indicator_of_notMem h _
  refine ⟨hz, ?_⟩
  obtain ⟨r, hr, he⟩ := hd
  rw [Set.indicator_of_mem (Set.mem_univ d), Finset.sum_eq_single r _ (hz r),
    Set.indicator_of_mem hr]
  exact fun t _ ht => Set.indicator_of_notMem (fun h => ht (he t h)) _

section Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "H" => RestrictionSplitCentre.canonicalRationalSubgroup F G
local notation "vol" => RestrictionSplitCentre.canonicalMeasure F G

omit [IsAffine G.X.left] in
include hν in
private theorem cut_invariant (I : Index b.perm) (p : V T)
    (hP : parabolic i ν (roots b.perm I) ≤ Γ) :
    IsLocallyBoundedInvariant (parabolic i ν (roots b.perm I))
      (fun x : A => (tauHat hG hi D b.perm I (height hi hK hρ x - p) : ℂ)) := by
  obtain ⟨hm, hnorm, _⟩ := cutoffBounds F G hG T i hi ν hν D b.perm I K hK hρ p
  refine ⟨hm, fun _ _ => ⟨1, fun x _ => hnorm x⟩, ?_⟩
  intro t ht x
  let r : Γ := ⟨t, hP ht⟩
  obtain ⟨_, he⟩ := (cutoffStatement F G hG T i hi ν hν D).1 b.perm I K hK
  have e : (Quotient.mk _ r : Cosets b.perm I) = Quotient.mk _ (1 : Γ) := by
    have hr : r ∈ (parabolic i ν (roots b.perm I)).subgroupOf Γ := ht
    apply Eq.symm
    exact (LeftCosetSpace.mk_eq_mk_iff _ 1 r).mpr (by rw [inv_one, mul_one]; exact hr)
  have eq := (he p x r).2.symm.trans ((congrArg (cutoff hG hi D b.perm hK hρ I p x) e).trans
    (he p x 1).2)
  rw [Subgroup.coe_one, one_mul] at eq
  exact congrArg (Int.cast : ℤ → ℂ) eq

set_option maxHeartbeats 1200000 in
include hν in
/-- Descent and the analytic facts used for passing finite sums through
all three inner operations and the final quotient integral. -/
private theorem diagonal_data
    (hθ : FixesPair i ν θ) (hb : b.Transports) (p : V T)
    (ω : A →* Circle) (hω : Continuous ω) (hΓ : ∀ g ∈ Γ, ω g = 1) (hZ : ∀ z ∈ Z, ω z = 1)
    (f : A → ℂ) (hf : Endoscopy.Truncation.KernelTest (F := F) (G := G) 1 (average hG f))
    (s : Set A) (hs : s = Set.univ ∨ ∃ o : Classes θ, s = o.val)
    (hB : (∀ I : Index b.perm, let J := roots b.perm I
      (∀ d ∈ parabolic i ν J, ∀ u : lattice i ν J,
        d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) ∧
      (∀ t ∈ parabolic i ν J, ∀ y, kernel i ν hG J θ ω f s (t * y) (t * y) =
        kernel i ν hG J θ ω f s y y)) →
      let k := diagonal hG hi D b hK hρ p ω f s
      (∀ z ∈ Z, ∀ y, k (z * y) = k y) → ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖k x‖ ≤ B) :
    let kX := quotientDiagonal hG hi D b hK hρ p ω f s
    Measurable kX ∧ (∀ x, kX (LeftCosetSpace.mk H x) = diagonal hG hi D b hK hρ p ω f s x) ∧
    Integrable kX vol ∧
    ∀ (I : Index b.perm) (x : A),
      let J := roots b.perm I
      haveI : IsClosed (unipotent i ν J : Set A) :=
        AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)
      let dq := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (radical i ν J)
      (∀ n : unipotent i ν J, Summable (fun d : parabolic i ν J => s.indicator
        (fun t => (ω x : ℂ) * average hG f (x⁻¹ * t * adelicPointsIso F θ (n.val * x))) d.val)) ∧
      Integrable (quotientSum (parabolic i ν J) (unipotent i ν J) (lattice i ν J)
        (adelicPointsIso F θ).toMulEquiv ω (average hG f) s x x) dq ∧
      Summable (fun c : Cosets b.perm I =>
        let y := (c.out : Γ).val * x
        (tauHat hG hi D b.perm I (height hi hK hρ y - p) : ℂ) * kernel i ν hG J θ ω f s y y) := by
  let := indices hG hi b.perm
  let J := roots b.perm
  let P := fun I => parabolic i ν (J I)
  let cut := fun I x => (tauHat hG hi D b.perm I (height hi hK hρ x - p) : ℂ)
  let ker := fun I => kernel i ν hG (J I) θ ω f s
  have hS := kernelStructure F G hG T i hi ν hν θ b hb
  have hP (I) : P I ≤ Γ := (hS I).2.2.2.1
  have hstable (I) : ∀ d ∈ P I, ∀ u : lattice i ν (J I),
      d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s := by
    rcases hs with rfl | ⟨o, rfl⟩
    · exact fun _ _ _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _)
    · exact classStability jordan F G hG T i hi ν hν θ hθ b hb I o
  have hparI (I) :=
    let hu := hS I
    let hn := hu.2.2.2.2
    parabolicDescent (Standard.unipotentHom i ν (J I)) hG hu.1 hu.2.1 hu.2.2.1
      (P I) (adelicPointsIso F θ) ω (average hG f) s (hP I) hn.1 hn.2.1 hn.2.2.1
      (fun t ht => (hn.2.2.2.1 t).mpr ht) (fun z hz => (hn.2.2.2.2.1 z).mpr hz)
      hω hΓ hZ hf (hstable I)
  have hinv (I) (t : A) (ht : t ∈ P I) (x : A) : ker I (t * x) (t * x) = ker I x x := by
    refine (hparI I).2.2.2.2.2 t ht t ht ?_ x x
    rcases hs with rfl | ⟨o, rfl⟩
    · exact fun _ _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _)
    · exact fun d hd => ((jordan F G hG θ).2.2 o).2.2 t (hP I ht) d (hP I hd)
  have hc (I) := cutoffBounds F G hG T i hi ν hν D b.perm I K hK hρ p
  obtain ⟨hcos, hloc, hm, hpull⟩ := diagonalDescent hG P (exponent b.perm) cut ker hP
    (fun I => cut_invariant hG hi hν D b hK hρ I p (hP I))
    (fun I => (hparI I).2.2.2.1) hinv
    (fun I z hz x => ⟨(hc I).2.2.1 z hz x, (hparI I).2.2.2.2.1 ⟨z, hz⟩ ⟨z, hz⟩ x x⟩)
    (fun I => (hc I).2.2.2)
  obtain ⟨B, _, hbound⟩ := hB (fun I => ⟨hstable I, hinv I⟩)
    (fun z hz => hloc.2.2 z ((show Z ≤ H from le_sup_left) hz))
  refine ⟨hm, hpull, ?_, fun I x => ?_⟩
  · let := RestrictionSplitCentre.canonicalMeasure_isFiniteMeasure hG
    exact Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall
      fun q => hbound (q.out : A))
  · exact ⟨fun n => ((hparI I).1 x x n).1, (hparI I).2.2.1 x x,
      (hcos I Quotient.out (fun c => Quotient.out_eq c) x).summable⟩

end Adelic

end FixedConvergence
open FixedConvergence

set_option maxHeartbeats 1800000 in
/-- Assemble the descent, growth and class support results at the given Siegel data. -/
theorem fixedConvergence : FixedConvergenceStatement := by
  classical
  intro F _ _ G _ _ _ hG T i _ hi ν hν D θ hθ b hb K hK hρ C T₁ hCK hcov hpart
    A Γ Z H vol Ω hΩ
  obtain ⟨c, hB⟩ := boundedness cutoffBounds expansion orbitPairing siegelSupport
    kernelGrowthStatement radicalDecay relativeDecay F G hG T i hi ν hν D θ hθ b hb K hK hρ
    C T₁ hCK hcov hpart
  obtain ⟨S, hS, hmeet⟩ := classFiniteness jordan classStability siegelSupport
    F G hG T i hi ν hν θ hθ b hb Ω hΩ
  let u := hS.toFinset
  refine ⟨c, u, ?_⟩
  intro ω hω hΓ hZ f hf hsub p hp k kX ko
  let J := roots b.perm
  let P := fun I => parabolic i ν (J I)
  let cut := fun I x => (tauHat hG hi D b.perm I (height hi hK hρ x - p) : ℂ)
  let ker := fun g s I => kernel i ν hG (J I) θ ω g s
  let qd := quotientDiagonal hG hi D b hK hρ p ω
  let term := fun (g : A → ℂ) (x n d : A) =>
    (ω x : ℂ) * average hG g (x⁻¹ * d * adelicPointsIso F θ (n * x))
  let valid := fun (g : A → ℂ) (s : Set A) => IsAdelicTestFunction F G g ∧
    Function.support g ⊆ Ω ∧ (s = Set.univ ∨ ∃ o : Classes θ, s = o.val)
  have hcentral := (centralAverageStatement hG Ω hΩ).2.2
  have hdata (g s) (hg : valid g s) :=
    diagonal_data hG hi hν D b hK hρ hθ hb p ω hω hΓ hZ
      g (hcentral g hg.1.1.1 hg.2.1).2.1 s hg.2.2 (hB p hp ω g s hg.1)
  -- The empty sum, a class sum and a two-term linear combination use the same exchanges.
  have combine {R : Type} (v : Finset R) (a : R → ℂ) (g₀ : A → ℂ) (s₀ : Set A)
      (g : R → A → ℂ) (s : R → Set A) (hv : ∀ r ∈ v, valid (g r) (s r))
      (e : ∀ (I : Index b.perm) (x : A) (n : unipotent i ν (J I)) (d : P I),
        s₀.indicator (term g₀ x n.val) d.val =
        ∑ r ∈ v, a r * (s r).indicator (term (g r) x n.val) d.val)
      (q : RestrictionSplitCentre.CanonicalQuotient F G) :
      qd g₀ s₀ q = ∑ r ∈ v, a r * qd (g r) (s r) q := by
    let := indices hG hi b.perm
    have hinner (r) (hr : r ∈ v) := (hdata (g r) (s r) (hv r hr)).2.2.2
    refine modified_combination v a Γ P (exponent b.perm) cut (ker g₀ s₀)
      (fun r => ker (g r) (s r)) (q.out : A)
      (fun r hr I => (hinner r hr I (q.out : A)).2.2) ?_
    intro I x
    have : IsClosed (unipotent i ν (J I) : Set A) :=
      AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Standard.unipotentHom i ν (J I))
    exact parabolic_combination v a (P I) (unipotent i ν (J I)) (lattice i ν (J I))
      (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (radical i ν (J I)))
      (adelicPointsIso F θ).toMulEquiv ω x (average hG g₀) s₀ (fun r => average hG (g r)) s
      (fun r hr => (hinner r hr I x).1) (fun r hr => (hinner r hr I x).2.1) (e I x)
  constructor
  · intro s hs
    have hfs : valid f s := ⟨hf, hsub, hs⟩
    obtain ⟨hm, hq, hi₁, _⟩ := hdata f s hfs
    refine ⟨hm, hq, hi₁, ?_⟩
    intro g hg hsub' a
    have hgs : valid g s := ⟨hg, hsub', hs⟩
    have havg (y : A) : average hG (a • f + g) y = a * average hG f y + average hG g y := by
      unfold average centralAverage
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (((hcentral f hf.1.1 hsub).1 y).const_mul a)
        ((hcentral g hg.1.1 hsub').1 y), integral_const_mul]
    have hlin (q) : qd (a • f + g) s q = a * qd f s q + qd g s q := by
      suffices h : qd (a • f + g) s q =
          ∑ j : Bool, (if j then a else 1) * qd (if j then f else g) s q by simpa using h
      refine combine Finset.univ (fun j : Bool => if j then a else 1) (a • f + g) s
        (fun j => if j then f else g) (fun _ => s) (by intro j _; cases j; exact hgs; exact hfs) ?_ q
      intro I x n d
      by_cases hd : d.val ∈ s
      · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
          Set.indicator_of_mem hd, term, havg, mul_add]
        rw [mul_left_comm (ω x : ℂ) a]
      · simp [Set.indicator_of_notMem hd]
    change (∫ q, qd (a • f + g) s q ∂vol) = _
    rw [funext hlin, integral_add (hi₁.const_mul a) (hdata g s hgs).2.2.1, integral_const_mul]
  have hvalid (o : Classes θ) : valid f o.val := ⟨hf, hsub, .inr ⟨o, rfl⟩⟩
  have hclasses (I : Index b.perm) (x : A) (n : unipotent i ν (J I)) (d : P I) :=
    partition u (fun o : Classes θ => o.val) (term f x n.val) d.val
      ((jordan F G hG θ).2.1 d.val
        ((kernelStructure F G hG T i hi ν hν θ b hb I).2.2.2.1 d.property))
      (by
        intro hn o hd
        have hn' : average hG f (x⁻¹ * d.val * adelicPointsIso F θ (n.val * x)) ≠ 0 :=
          right_ne_zero_of_mul hn
        obtain ⟨z, y, hy, he⟩ := (hcentral f hf.1.1 hsub).2.2.1 _ hn'
        apply hS.mem_toFinset.mpr
        apply hmeet I x d.val d.property n.val n.property z.val⁻¹ (Z.inv_mem z.property) _ o hd
        rw [he, inv_mul_cancel_left]
        exact hy)
  have hz (o : Classes θ) (ho : o ∉ u) : ko o = 0 := by
    funext q
    have he := combine (∅ : Finset (Classes θ)) (fun _ => 1) f o.val (fun _ => f)
      (fun r => r.val) (fun r _ => hvalid r)
      (fun I x n d => by rw [Finset.sum_empty]; exact (hclasses I x n d).1 o ho) q
    rw [Finset.sum_empty] at he
    exact he
  refine ⟨hz, class_sums u (kX Set.univ) ko (fun o => (hdata f o.val (hvalid o)).2.2.1) hz ?_⟩
  intro q
  have he := combine u (fun _ => 1) f Set.univ (fun _ => f) (fun o => o.val)
    (fun o _ => hvalid o)
    (fun I x n d => by simpa only [one_mul] using (hclasses I x n d).2) q
  simpa only [one_mul] using he

end Langlands.TraceFormula.GeometricKernel.Adelic

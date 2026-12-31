import Langlands.TraceFormula.Local.EquisingularSupportStatement
import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobian
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.Endoscopy.SimultaneousTransfer.FixedTangent
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionFixes
import Langlands.GroupScheme.Rational.LeviRetraction

/-! # Uniform control of the support in Iwasawa coordinates -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w

namespace EquisingularSupport

section Inversion

variable {F : Type u} [Field F] {d : ℕ}

/-- One correction in each nonzero graded piece suffices to invert a triangular
map. The number of steps is bounded independently of the filtration. -/
def solve (A : Module.End F (Fin d → F)) (f : (Fin d → F) → (Fin d → F))
    (z : Fin d → F) : ℕ → (Fin d → F)
  | 0 => 0
  | n + 1 =>
    let x := solve A f z n
    x + (LinearMap.toMatrix' A)⁻¹ *ᵥ (z - f x)

theorem solve_apply (A : Module.End F (Fin d → F)) (hA : A.det ≠ 0)
    (f : (Fin d → F) → (Fin d → F)) (N : ℕ) (W : ℕ → Submodule F (Fin d → F))
    (h0 : W 0 = ⊤) (hN : W N = ⊥) (hanti : Antitone W)
    (hW : ∀ k x, x ∈ W k → A x ∈ W k)
    (htri : ∀ k x v, v ∈ W k → f (x + v) - f x - A v ∈ W (k + 1))
    (x : Fin d → F) : solve A f (f x) d = x := by
  let B := (LinearMap.toMatrix' A)⁻¹
  have hBA (z) : B *ᵥ (A z) = z := by
    have hu : IsUnit (LinearMap.toMatrix' A).det := by
      rwa [LinearMap.det_toMatrix', isUnit_iff_ne_zero]
    rw [← LinearMap.toMatrix'_mulVec A z, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hB (k v) (hv : v ∈ W k) : B *ᵥ v ∈ W k := by
    have he : (W k).map A = W k :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.map_le_iff_le_comap.mpr (fun _ hy => hW k _ hy))
        ((A.equivOfDetNeZero hA).finrank_map_eq (W k))
    rw [← he] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rwa [hBA]
  have step (k n) (h : x - solve A f (f x) n ∈ W k) :
      x - solve A f (f x) (n + 1) ∈ W (k+1) := by
    let y := solve A f (f x) n
    have ht := hB _ _ (htri k y (x - y) h)
    rw [add_sub_cancel, mulVec_sub, hBA] at ht
    change x - (y + B *ᵥ (f x - f y)) ∈ W (k+1)
    rw [← sub_sub, ← neg_sub (B *ᵥ (f x - f y))]
    exact (W (k+1)).neg_mem ht
  have h (k n : ℕ) (hn : d ≤ n + Module.finrank F (W k)) :
      x - solve A f (f x) n ∈ W k := by
    induction k generalizing n with
    | zero => rw [h0]; exact Submodule.mem_top
    | succ k ih =>
      rcases (hanti (Nat.le_succ k)).eq_or_lt with h | h
      · rw [h] at hn ⊢
        exact ih _ hn
      · have hlt : Module.finrank F (W (k + 1)) < Module.finrank F (W k) :=
          Submodule.finrank_lt_finrank_of_lt h
        have hle : Module.finrank F (W k) ≤ d := by
          simpa using (W k).finrank_le
        cases n with
        | zero => omega
        | succ n => exact step k n (ih n (by omega))
  have he := h N d (Nat.le_add_right _ _)
  rw [hN, Submodule.mem_bot, sub_eq_zero] at he
  exact he.symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem continuous_solve {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    (A : Y → Module.End F (Fin d → F)) (f : Y → (Fin d → F) → (Fin d → F))
    (a : T → Y) (ha : Continuous a)
    (hc : Continuous fun y => LinearMap.toMatrix' (A y))
    (hn : ∀ t, (A (a t)).det ≠ 0)
    (hf : Continuous fun p : Y × (Fin d → F) => f p.1 p.2)
    (z : T → (Fin d → F)) (hz : Continuous z) (n : ℕ) :
    Continuous fun t => solve (A (a t)) (f (a t)) (z t) n := by
  have hi : Continuous fun t => (LinearMap.toMatrix' (A (a t)))⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun y =>
      (continuousAt_matrix_inv _ ?_).comp (hc.comp ha).continuousAt
    simp only [funext Ring.inverse_eq_inv, LinearMap.det_toMatrix']
    exact continuousAt_inv₀ (hn y)
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [solve]
    exact ih.add (hi.matrix_mulVec (hz.sub (hf.comp (ha.prodMk ih))))

end Inversion

section Chart

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type*} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)

/-- The radical action of `m⁻¹p` intertwines the inverse actions at `p`
and its conjugate by `m`. -/
theorem intertwine (p : Y) (m : M) (v : P.U) :
    (P.adU (C.conj m p)).symm (P.adU (C.left m⁻¹ p) v) =
      P.adU (C.left m⁻¹ p) ((P.adU p).symm v) := by
  let q := C.left m⁻¹ p
  have hm (u : P.U) : P.i m * (P.adU q u).val = (P.adU p u).val * P.i m := by
    rw [P.restrict, P.restrict, show P.j q = B.left (P.i m⁻¹) (P.j p) from P.left _ _,
      B.ad_left, MulEquiv.trans_apply, MulAut.conj_apply, map_inv, inv_inv]
    group
  obtain ⟨u, rfl⟩ := (P.adU p).surjective v
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply (P.adU (C.conj m p)).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  symm
  apply Subtype.ext
  change (P.adU (C.conj m p) (P.adU q u)).val = (P.adU q (P.adU p u)).val
  rw [P.restrict, P.restrict q (P.adU p u), show C.conj m p = C.right q m from rfl, P.right]
  apply (B.left_bijective (B.right (P.j q) (P.i m))).injective
  change B.left _ _ = B.left _ _
  rw [← B.right_eq_left_ad, ← B.right_mul, hm, B.right_mul,
    B.right_eq_left_ad (P.j q) (P.adU p u).val, B.commute]

end Chart

open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

section Radical

variable (L : LeviCoordinates θ τ)

omit [LocallyOfFiniteType M.X.hom] in
theorem continuous_inverse_action :
    Continuous fun q : rationalPoints M × L.chart.U => (L.chart.adU q.1).symm q.2 := by
  have h (y : rationalPoints M) (u : L.chart.U) :
      ((L.chart.adU y).symm u).val =
        (rationalPoints.mapEquiv θ).symm ((L.chart.j y)⁻¹ * u.val * L.chart.j y) := by
    apply (rationalPoints.mapEquiv θ).injective
    rw [MulEquiv.apply_symm_apply]
    have hs := (rationalTwist θ).right_eq_left_ad (L.chart.j y) ((L.chart.adU y).symm u).val
    rw [← L.chart.restrict, ContinuousMulEquiv.apply_symm_apply] at hs
    change L.chart.j y * rationalPoints.mapEquiv θ _ = u.val * L.chart.j y at hs
    exact (eq_inv_mul_iff_mul_eq.mpr hs).trans (mul_assoc _ _ _).symm
  apply IsInducing.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def, h]
  have hi : Continuous (rationalPoints.mapEquiv θ).symm :=
    continuous_rationalPointMap F θ.inv.hom.hom
  have hj : Continuous fun q : rationalPoints M × L.chart.U => L.chart.j q.1 :=
    L.chart.continuous_j.comp continuous_fst
  exact hi.comp ((hj.inv.mul (continuous_subtype_val.comp continuous_snd)).mul hj)

variable {d : ℕ} (E : (Fin d → F) ≃ₜ L.chart.U)
  (A B : rationalPoints M → Module.End F (Fin d → F))
  (ha : ∀ y x, L.chart.adU y (E x) = E (A y x))
  (hb : ∀ y x, (L.chart.adU y).symm (E x) = E (B y x))

omit [LocallyOfFiniteType M.X.hom] in
include hb in
theorem continuous_displacement :
    Continuous (fun y => LinearMap.toMatrix' (LinearMap.id - B y)) := by
  apply continuous_matrix
  intro i j
  have hc : Continuous fun y => B y (Pi.single j 1) := by
    have h := E.symm.continuous.comp ((continuous_inverse_action L).comp
      (continuous_id.prodMk (continuous_const (y := E (Pi.single j 1)))))
    simpa only [Function.comp_def, id_eq, hb, Homeomorph.symm_apply_apply] using h
  simp only [LinearMap.toMatrix'_apply, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply]
  exact continuous_const.sub (continuous_apply i |>.comp hc)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
include ha hb in
theorem det_conj (p m : rationalPoints M) :
    LinearMap.det (LinearMap.id - B ((rationalTwist τ).conj m p)) =
      LinearMap.det (LinearMap.id - B p) := by
  let q := (rationalTwist τ).left m⁻¹ p
  have hinj : Function.Injective (A q) := by
    intro x y h
    apply E.injective
    apply (L.chart.adU q).injective
    rw [ha, ha, h]
  have hne : (A q).det ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hinj)
  have hs : (LinearMap.id - B ((rationalTwist τ).conj m p)).comp (A q) =
      (A q).comp (LinearMap.id - B p) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    congr 1
    apply E.injective
    rw [← hb, ← ha, ← ha, ← hb]
    exact intertwine L.chart p m (E v)
  have h := congrArg LinearMap.det hs
  rw [LinearMap.det_comp, LinearMap.det_comp, mul_comm (A q).det] at h
  exact mul_right_cancel₀ hne h

omit [LocallyOfFiniteType M.X.hom] in
theorem compact_radical
    (hneg : ∀ x, E (-x) = (E x)⁻¹)
    (hB : ∀ y x, (L.chart.adU y).symm (E x) = E (B y x))
    (hW : ∀ y, ∃ (N : ℕ) (W : ℕ → Submodule F (Fin d → F)),
      W 0 = ⊤ ∧ W N = ⊥ ∧ Antitone W ∧
      (∀ k x, x ∈ W k → B y x ∈ W k) ∧
      ∀ k a b s t, s ∈ W k → t ∈ W k →
        E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (k + 1))
    (S : Set (rationalPoints M × L.chart.U)) (hS : IsCompact S)
    (hne : ∀ q ∈ S, LinearMap.det (LinearMap.id - B q.1) ≠ 0) :
    ∃ K : Set L.chart.U, IsCompact K ∧
      ∀ y u, (y, L.chart.commutator y u) ∈ S → u ∈ K := by
  let D (y) := LinearMap.id - B y
  let f (y) (x) := E.symm (L.chart.commutator y (E x))
  have hf : Continuous fun p : rationalPoints M × (Fin d → F) => f p.1 p.2 := by
    have he := E.continuous.comp (continuous_snd (X := rationalPoints M))
    exact E.symm.continuous.comp
      (((continuous_inverse_action L).comp (continuous_fst.prodMk he.inv)).mul he)
  let back (q : S) := E (solve (D q.val.1) (f q.val.1) (E.symm q.val.2) d)
  have hc : Continuous back := by
    have h₁ : Continuous fun q : S => q.val.1 := continuous_fst.comp continuous_subtype_val
    have hz : Continuous fun q : S => E.symm q.val.2 :=
      E.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hD : Continuous fun y => LinearMap.toMatrix' (D y) :=
      continuous_displacement L E B hB
    have hback := continuous_solve D f (fun q : S => q.val.1) h₁ hD
      (fun q => hne _ q.property) hf (fun q => E.symm q.val.2) hz d
    exact E.continuous.comp hback
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  refine ⟨Set.range back, isCompact_range hc, ?_⟩
  intro y u hu
  obtain ⟨x, rfl⟩ := E.surjective u
  refine ⟨⟨_, hu⟩, ?_⟩
  change E (solve (D y) (f y) (f y x) d) = E x
  obtain ⟨N, W, h₀, hN, hanti, hs, hm⟩ := hW y
  apply congrArg E
  refine solve_apply _ (hne _ hu) (f y) N W h₀ hN hanti
    (fun k v hv => (W k).sub_mem hv (hs k v hv)) ?_ x
  intro k a v hv
  have ht := hm k (-(B y a)) a (-(B y v)) v ((W k).neg_mem (hs k v hv)) hv
  simp only [f, ParabolicChart.commutator, ← hneg, hB, map_neg, map_add,
    neg_add, LinearMap.sub_apply, LinearMap.id_apply]
  rw [sub_eq_add_neg v, add_comm v (-(B y v))]
  exact ht

theorem uniform_radical [CharZero F] (p : rationalPoints M)
    (hfix : ∀ x : Additive (lieKernel L.U F),
      Lie.targetMapLinear (L.action p).hom F x = x → x = 0)
    (S : Set (rationalPoints G)) (hS : IsCompact S) :
    ∃ K : Set L.chart.U, IsCompact K ∧ ∀ᶠ y in 𝓝 p,
      ∀ (m : rationalPoints M) (u : L.chart.U) (k : L.chart.K),
        (rationalTwist θ).conj (L.chart.i m * (u.val * k.val)) (L.chart.j y) ∈ S → u ∈ K := by
  obtain ⟨n, e, H, _, hneg, ha, hb, hW⟩ := L.expCoordinates
  let A := L.coordinateAction e
  let B (y) := e.toLinearMap ∘ₗ Lie.targetMapLinear (L.action y).inv F ∘ₗ e.symm.toLinearMap
  change ∀ y x, L.chart.adU y (H x) = H (A y x) at ha
  change ∀ y x, (L.chart.adU y).symm (H x) = H (B y x) at hb
  have hAB (y x) : A y (B y x) = x := by
    apply H.injective
    rw [← ha, ← hb, ContinuousMulEquiv.apply_symm_apply]
  let δ (y) := LinearMap.det (LinearMap.id - B y)
  have hδ : δ p ≠ 0 := by
    apply mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
    apply not_not.mpr
    apply LinearMap.ker_eq_bot.mpr
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    have hx' := hAB p x
    rw [← hx] at hx'
    apply e.symm.injective
    refine (hfix (e.symm x) ?_).trans e.symm.map_zero.symm
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hx'
  have hd : Continuous δ := by
    simpa only [LinearMap.det_toMatrix'] using
      (continuous_displacement L H B hb).matrix_det
  obtain ⟨T, ht, htc, htn⟩ := exists_mem_nhds_isClosed_subset (isOpen_ne.mem_nhds hδ)
  let W := L.chart.conjPreimage S ∩ (fun q : rationalPoints M × L.chart.U => δ q.1) ⁻¹' T
  have hw : IsCompact W := (L.chart.isCompact_conjPreimage hS).inter_right
    (htc.preimage (hd.comp continuous_fst))
  have hw' : ∀ q ∈ W, δ q.1 ≠ 0 := fun _ h => htn h.2
  have hh := compact_radical L H B hneg hb
  suffices h : ∃ K : Set L.chart.U, IsCompact K ∧
      ∀ y u, (y, L.chart.commutator y u) ∈ W → u ∈ K by
    obtain ⟨K, hk, hu⟩ := h
    refine ⟨K, hk, ?_⟩
    filter_upwards [(hd.tendsto p).eventually (show ∀ᶠ a in 𝓝 (δ p), a ∈ T from ht)]
      with y hy m u k h
    rw [L.chart.conj_iuk] at h
    apply hu ((rationalTwist τ).conj m y)
    refine ⟨L.chart.mem_conjPreimage k h, ?_⟩
    change δ ((rationalTwist τ).conj m y) ∈ T
    unfold δ
    rw [det_conj L H A B ha hb]
    exact hy
  refine hh ?_ W hw hw'
  intro y
  obtain ⟨N, J, hj, hn, hanti, hmap, hmul⟩ := hW y
  refine ⟨N, J, hj, hn, hanti, ?_, hmul⟩
  intro k x hx
  rw [← hmap k] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  have hv' : B y (A y v) = v := by
    apply H.injective
    rw [← hb, ← ha, ContinuousMulEquiv.symm_apply_apply]
  exact hv'.symm ▸ hv

end Radical

variable {I : Type v} [Finite I] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (D : ParabolicHeights θ τ I V)
  [IsAffineHom G.X.hom] {p : rationalPoints M} (C : PointCentralizer θ (D.point p))
  (hs : D.EquisingularAt C)

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
include hs in
theorem radical_fixed :
    let L := D.parabolic D.base
    ∀ x : Additive (lieKernel L.U F), Lie.targetMapLinear (L.action p).hom F x = x → x = 0 := by
  intro L x hx
  have : IsIso (subgroupMultiplication L.levi L.radical) := L.decomposition
  have : Mono L.incl.hom.hom := L.parabolic.isClosedSubgroup.mono_overHom
  have : Mono L.radical.hom.hom := L.unipotent.1.isClosedSubgroup.mono_overHom
  have hfix : Lie.targetMapLinear (L.radical ≫ L.incl) F x ∈
      LinearMap.ker (LinearMap.id - adjointDifferential θ (D.point p)) := by
    change _ ∈ LinearMap.ker (LinearMap.id - adjointDifferential θ (L.chart.j p))
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      adjointDifferential, ← targetMapLinear_comp_apply, ← L.square,
      targetMapLinear_comp_apply (L.action p).hom, hx]
  rw [fixedTangent G θ (D.point p) C.Z C.i C.represents] at hfix
  obtain ⟨z, hz⟩ := hfix
  obtain ⟨k, hk⟩ := hs
  rw [← hk] at hz
  have he : (z.toMul.val ≫ k.hom.hom) ≫ L.levi.hom.hom = x.toMul.val ≫ L.radical.hom.hom := by
    apply (cancel_mono L.incl.hom.hom).mp
    simp only [Category.assoc]
    exact congrArg (fun w => w.toMul.val) hz
  have hkz := congrArg (leviComponent L.levi L.radical) he
  rw [leviComponent_comp_levi, leviComponent_comp_radical] at hkz
  rw [hkz, MonObj.one_comp] at he
  apply Additive.toMul.injective
  apply Subtype.ext
  apply (cancel_mono L.radical.hom.hom).mp
  exact he.symm.trans (MonObj.one_comp _).symm

include hs in
theorem compact_mod_levi [CharZero F] (S : Set (rationalPoints G)) (hS : IsCompact S) :
    ∃ K : Set (rationalPoints G), IsCompact K ∧
      ∀ᶠ y in 𝓝 p, ∀ x, (rationalTwist θ).conj x (D.point y) ∈ S →
        ∃ (m : rationalPoints M) (g : rationalPoints G), g ∈ K ∧
          x = (D.parabolic D.base).chart.i m * g := by
  let L := D.parabolic D.base
  obtain ⟨K, hK, hu⟩ := uniform_radical L p (radical_fixed D C hs) S hS
  let f (q : L.chart.U × rationalPoints G) := q.1.val * q.2
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  refine ⟨f '' (K ×ˢ (L.chart.K : Set (rationalPoints G))),
    (hK.prod L.chart.compact).image hf, ?_⟩
  filter_upwards [hu] with y hy x hx
  obtain ⟨m, u, k, rfl⟩ := D.factor D.base x
  rw [mul_assoc] at hx ⊢
  exact ⟨m, _, ⟨(u, k.val), ⟨hy m u k hx, k.property⟩, rfl⟩, rfl⟩

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType M.X.hom] in
theorem small_multipliers (K : Set (rationalPoints G)) (hK : IsCompact K)
    (f : SchwartzBruhat (rationalPoints G)) :
    ∀ᶠ z in 𝓝 (1 : rationalPoints M), ∀ g ∈ K, ∀ y,
      f ((g⁻¹ * (D.parabolic D.base).chart.i z * g) * y) = f y := by
  let i := (D.parabolic D.base).chart.i
  apply hK.eventually_forall_of_forall_eventually
  intro g _
  have hc : Continuous fun q : rationalPoints M × rationalPoints G =>
      q.2⁻¹ * i q.1 * q.2 :=
    (continuous_snd.inv.mul (i.continuous.comp continuous_fst)).mul continuous_snd
  have ht := hc.tendsto (1, g)
  simp only [map_one, mul_one, inv_mul_cancel] at ht
  exact ht.eventually (eventually_forall_mul_eq f.locallyConstant f.hasCompactSupport)

include hs in
theorem tests [CharZero F] (f : SchwartzBruhat (rationalPoints G)) :
    ∀ᶠ z in 𝓝 (1 : rationalPoints M), z ∈ Subgroup.center (rationalPoints M) →
      ∀ x, f ((rationalTwist θ).conj x (D.point (z * p))) =
        f ((rationalTwist θ).conj x (D.point p)) := by
  let S := tsupport (f : rationalPoints G → ℂ)
  obtain ⟨K, hK, hk⟩ := compact_mod_levi D C hs S f.hasCompactSupport
  have hp := hk.self_of_nhds
  have ht : Tendsto (fun z : rationalPoints M => z * p) (𝓝 1) (𝓝 p) := by
    have h : Continuous fun z : rationalPoints M => z * p := continuous_id.mul continuous_const
    simpa only [one_mul] using h.tendsto 1
  filter_upwards [ht.eventually hk, small_multipliers D K hK f] with z hy hz hcen x
  by_cases h : (rationalTwist θ).conj x (D.point (z * p)) ∈ S ∨
      (rationalTwist θ).conj x (D.point p) ∈ S
  · obtain ⟨m, g, hg, rfl⟩ := h.elim (hy x) (hp x)
    let L := D.parabolic D.base
    let i := L.chart.i
    have hj : D.point (z * p) = i z * D.point p := L.chart.left z p
    have hm : i m * i z = i z * i m := by
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hcen m]
    rw [← hz g hg ((rationalTwist θ).conj (i m * g) (D.point p))]
    apply congrArg (f : rationalPoints G → ℂ)
    change (i m * g)⁻¹ * D.point (z * p) * rationalPoints.mapEquiv θ (i m * g) =
      g⁻¹ * i z * g * ((i m * g)⁻¹ * D.point p * rationalPoints.mapEquiv θ (i m * g))
    have hc := Commute.inv_left (show Commute (i m) (i z) from hm)
    rw [hj, _root_.mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left, hc.left_comm]
  · exact (image_eq_zero_of_notMem_tsupport (fun h₁ => h (.inl h₁))).trans
      (image_eq_zero_of_notMem_tsupport (fun h₂ => h (.inr h₂))).symm

end EquisingularSupport

/-- Compact control modulo the Levi and uniform local constancy of orbital tests. -/
theorem equisingularSupport : EquisingularSupportStatement.{u,v,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ θ τ I _ V _ _ _ D p C hs
  exact ⟨EquisingularSupport.compact_mod_levi D C hs, EquisingularSupport.tests D C hs⟩

end Langlands.TraceFormula.Local

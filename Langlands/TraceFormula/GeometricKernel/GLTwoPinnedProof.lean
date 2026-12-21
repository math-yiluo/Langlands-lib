import Langlands.TraceFormula.GeometricKernel.GLTwoPinned
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Pinning and descent for the signed inverse transpose on `GL₂` -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Matrix Ring

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme AdelicGroupPoints Endoscopy.Truncation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

local notation "N" => AdelicSubgroupPoints.adelicPoints ℚ group radical
local notation "Λ" => AdelicSubgroupPoints.rationalSubgroup ℚ group radical
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup ℚ group
local notation "H" => RestrictionSplitCentre.canonicalRationalSubgroup ℚ group
local notation "X" => LeftCosetSpace (borel.subgroupOf principal)
local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph ℚ 2
local notation "τ" => adelicPointsIso ℚ pinned

section Matrices

variable {R : Type} [CommRing R]

/-- The two-by-two adjugate cancels both the reversal and the signs. -/
theorem pinnedMatrix_two (g : GL (Fin 2) R) (i j : Fin 2) :
    (pinnedMatrix 2 R g).val i j = g.val.det⁻¹ʳ * g.val i j := by
  rw [pinnedMatrix_entry, Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
    Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]

private theorem pinnedMatrix_scalar (s : Rˣ) :
    pinnedMatrix 2 R (Matrix.GeneralLinearGroup.scalar (Fin 2) s) =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) s)⁻¹ := by
  apply Units.ext
  ext i j
  rw [pinnedMatrix_entry, ← map_inv]
  change (-1 : R) ^ i.val * (Matrix.scalar (Fin 2) s⁻¹.val) j.rev i.rev * (-1) ^ j.val =
    (Matrix.scalar (Fin 2) s⁻¹.val) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, Fin.rev]

private theorem pinnedMatrix_det_one (g : GL (Fin 2) R) (h : g.val.det = 1) :
    pinnedMatrix 2 R g = g := by
  apply Units.ext
  ext i j
  rw [pinnedMatrix_two, h, Ring.inverse_one, one_mul]

end Matrices

private theorem adelic_refl (x : Points) : adelicPointsIso ℚ (Iso.refl group) x = x := by
  change x ≫ 𝟙 _ = x
  exact Category.comp_id x

theorem adelic_pinned (x : Points) : E (τ x) = pinnedMatrix 2 (Adeles ℚ) (E x) :=
  affinePointsEquiv_pinnedIso (CommRingCat.of ℚ) 2 (CommAlgCat.of ℚ (Adeles ℚ)) x

private theorem pinned_ne_refl : pinned ≠ Iso.refl group := by
  intro h
  let s : ℚˣ := Units.mk0 2 (by norm_num)
  let g := Matrix.GeneralLinearGroup.scalar (Fin 2) s
  let e := GeneralLinearGroupPoints.rationalEquiv ℚ 2
  have he : e (e.symm g ≫ pinned.hom.hom.hom) = pinnedMatrix 2 ℚ (e (e.symm g)) :=
    affinePointsEquiv_pinnedIso (CommRingCat.of ℚ) 2 (CommAlgCat.of ℚ ℚ) _
  rw [h, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id, e.apply_symm_apply,
    pinnedMatrix_scalar, ← map_inv] at he
  have hs : (s : ℚ) = (↑s⁻¹ : ℚ) := congrArg (fun m : GL (Fin 2) ℚ => m.val 0 0) he
  norm_num [s] at hs

private theorem pinned_centre (z : Points) (hz : z ∈ Z) : τ z = z⁻¹ := by
  obtain ⟨s, _, hs⟩ := (GeneralLinearGroupPoints.mem_splitCentre_iff ℚ 2 (by decide) z).mpr hz
  apply (E).injective
  rw [adelic_pinned, map_inv, ← hs]
  exact pinnedMatrix_scalar s

private theorem pinned_radical (n : N) : τ n.val = n.val := by
  apply (E).injective
  rw [adelic_pinned]
  apply pinnedMatrix_det_one
  let w := Langlands.GeneralLinear.twoBlockWeight (rfl : 1 + 1 = 2)
  have h : ∀ i j, w i ≤ w j → (E n.val).val i j = (1 : Matrix (Fin 2) (Fin 2) (Adeles ℚ)) i j :=
    (GroupScheme.GeneralLinear.mem_blockUnipotent_affinePoints_iff (CommRingCat.of ℚ)
      (CommAlgCat.of ℚ (Adeles ℚ)) w n.val).mp n.property
  rw [Matrix.det_fin_two, h 0 0 le_rfl, h 1 1 le_rfl, h 1 0 (by decide)]
  simp

private theorem pinned_ray (u : ℝ) : τ (ray u) = ray u := by
  apply (E).injective
  rw [adelic_pinned]
  apply pinnedMatrix_det_one
  unfold ray
  rw [ContinuousMulEquiv.apply_symm_apply]
  let a := PositiveRealTorus.expUnit (u / 2)
  have ha : PositiveRealTorus.expUnit (-(u / 2)) = a⁻¹ := Units.ext rfl
  change (Matrix.diagonal (fun i : Fin 2 => (PositiveRealIdeles.full ℚ
    (PositiveRealTorus.expUnit (if i = 0 then u / 2 else -(u / 2))) : Adeles ℚ))).det = 1
  simp [ha, a]

open RankinSelbergGlobal.Unfolding in
private theorem pinned_principal (g : principal) :
    ∃ g' : principal, g'.val = τ g.val ∧ rationalSubgroupEquiv ℚ 2 g' =
      pinnedMatrix 2 ℚ (rationalSubgroupEquiv ℚ 2 g) := by
  obtain ⟨g', hg'⟩ := (rationalSubgroupEquiv ℚ 2).surjective
    (pinnedMatrix 2 ℚ (rationalSubgroupEquiv ℚ 2 g))
  refine ⟨g', ?_, hg'⟩
  apply (E).injective
  rw [adelic_pinned]
  change GeneralLinearGroupPoints.adelicEquiv ℚ 2 g'.val =
    pinnedMatrix 2 (Adeles ℚ) (GeneralLinearGroupPoints.adelicEquiv ℚ 2 g.val)
  rw [← adelicEquiv_rationalSubgroupEquiv, ← adelicEquiv_rationalSubgroupEquiv, hg']
  exact (pinnedMatrix_map (algebraMap ℚ (Adeles ℚ)) _).symm

private theorem pinned_borel (hc : CutoffStatement) (b : Points) (hb : b ∈ borel) :
    τ b ∈ borel := by
  let g : principal := ⟨b, hc.1 hb⟩
  obtain ⟨g', he, hmat⟩ := pinned_principal g
  have hu := (hc.2.1 g).mp hb
  change τ g.val ∈ borel
  rw [← he, hc.2.1 g', hmat]
  rw [Langlands.GeneralLinear.mem_upperTriangularSubgroup_iff] at hu ⊢
  intro i j hij
  rw [pinnedMatrix_two, hu i j hij, mul_zero]

private theorem siegel_image (σ : Points ≃ₜ* Points) (hray : ∀ u, σ (ray u) = ray u)
    (hu : ∀ b : Points, (E b).val 1 0 = 0 → (E (σ b)).val 1 0 = 0)
    (C : Set Points) (hC : IsCompact C) :
    ∃ D : Set Points, IsCompact D ∧ C ⊆ D ∧ ∀ u x, InSiegel C u x → InSiegel D u (σ x) := by
  refine ⟨C ∪ σ '' C, hC.union (hC.image σ.continuous), Set.subset_union_left, ?_⟩
  rintro u _ ⟨b, hb, k, hk, h, rfl⟩
  exact ⟨σ b, Or.inr ⟨b, hb, rfl⟩, σ k, Or.inr ⟨k, hk, rfl⟩, hu b h,
    by rw [map_mul, map_mul, hray]⟩

section Kernels

private local instance : IsClosed ((N) : Set Points) :=
  GeneralLinearBlockUnipotent.isClosed_adelicPoints ℚ (rfl : 1 + 1 = 2)

local notation "dq" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure ℚ group radical

variable (θ : group ≅ group) (ω : Points →* Circle) (f : Points → ℂ)

theorem twistedGroupKernel_eq (x y : Points) :
    twistedGroupKernel θ ω f x y = (ω y : ℂ) * groupKernel f x (adelicPointsIso ℚ θ y) :=
  tsum_mul_left

private theorem borelKernel_eq (x y : Points) :
    borelKernel f x y = ∫ q : LeftCosetSpace Λ, ∑' p : borel,
      average f (x⁻¹ * p.val * ((q.out : N).val * y)) ∂dq := by
  simp only [borelKernel, ordinaryKernel, parabolicKernel, quotientSum, rationalSum,
    Set.indicator_univ, MulEquiv.refl_apply, MonoidHom.one_apply, Circle.coe_one, one_mul]

theorem twistedBorelKernel_eq (hn : ∀ n : N, adelicPointsIso ℚ θ n.val = n.val)
    (x y : Points) : twistedBorelKernel θ ω f x y =
      (ω y : ℂ) * borelKernel f x (adelicPointsIso ℚ θ y) := by
  rw [borelKernel_eq, ← integral_const_mul]
  have hmul : ∀ n : N, (adelicPointsIso ℚ θ).toMulEquiv n.val = n.val := hn
  simp only [twistedBorelKernel, parabolicKernel, quotientSum, rationalSum,
    Set.indicator_univ, map_mul, hmul, tsum_mul_left]
  rfl

private theorem trivial_twist (t : ℝ) :
    twistedDiagonal (Iso.refl group) 1 f t = diagonal t f ∧
    twistedQuotientDiagonal (Iso.refl group) 1 f t = quotientDiagonal t f := by
  have hb : twistedBorelKernel (Iso.refl group) 1 f = borelKernel f := by
    funext x y
    rw [twistedBorelKernel_eq _ _ _ (fun n => adelic_refl n.val), adelic_refl]
    simp
  have hd : twistedDiagonal (Iso.refl group) 1 f t = diagonal t f := by
    funext x
    rw [twistedDiagonal, hb, twistedGroupKernel_eq, adelic_refl, diagonal]
    simp
  exact ⟨hd, funext fun q => congrFun hd (q.out : Points)⟩

private theorem rational_sum_translate (P : Subgroup Points) (a b : P) (x y : Points) :
    (∑' p : P, average f ((a.val * x)⁻¹ * p.val * (b.val * y))) =
      ∑' p : P, average f (x⁻¹ * p.val * y) := by
  let e := (Equiv.mulLeft a⁻¹).trans (Equiv.mulRight b)
  refine Eq.trans ?_ (e.tsum_eq (fun p : P => average f (x⁻¹ * p.val * y)))
  apply tsum_congr
  intro p
  change _ = average f (x⁻¹ * ((a.val⁻¹ * p.val) * b.val) * y)
  rw [mul_inv_rev]
  simp only [mul_assoc]

private theorem borel_left (a : borel) (x y : Points) :
    borelKernel f (a.val * x) y = borelKernel f x y := by
  rw [borelKernel_eq, borelKernel_eq]
  apply integral_congr_ae
  filter_upwards with q
  simpa only [OneMemClass.coe_one, one_mul] using
    rational_sum_translate f borel a 1 x ((q.out : N).val * y)

private theorem borel_right_test (w x y : Points) :
    borelKernel (fun g => f (g * w)) x y = borelKernel f x (y * w) := by
  rw [borelKernel_eq, borelKernel_eq]
  apply integral_congr_ae
  filter_upwards with q
  apply tsum_congr
  intro p
  simp only [average, centralAverage, mul_assoc]

private theorem average_central (ht : KernelTest (F := ℚ) (G := group) 1 (average f))
    (z w : Points) (hz : z ∈ Z) (hw : w ∈ Z) (x p n y : Points) :
    average f ((z * x)⁻¹ * p * (n * (w * y))) = average f (x⁻¹ * p * (n * y)) := by
  have hc : ∀ a ∈ Z, ∀ b, b * a = a * b := fun a ha =>
    Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center ℚ group ha)
  have he : (z * x)⁻¹ * p * (n * (w * y)) = z⁻¹ * w * (x⁻¹ * p * (n * y)) := by
    rw [mul_inv_rev, hc z⁻¹ ((Z).inv_mem hz), ← mul_assoc n w, hc w hw,
      mul_assoc w n, ← mul_assoc _ w, hc w hw, mul_assoc, mul_assoc, mul_assoc,
      ← mul_assoc w z⁻¹, hc z⁻¹ ((Z).inv_mem hz) w]
    simp only [mul_assoc]
  rw [he]
  simpa only [MonoidHom.one_apply, inv_one, Circle.coe_one, one_mul] using
    ht.character ⟨z⁻¹ * w, (Z).mul_mem ((Z).inv_mem hz) hw⟩ (x⁻¹ * p * (n * y))

private theorem central_kernels (ht : KernelTest (F := ℚ) (G := group) 1 (average f))
    (z w : Points) (hz : z ∈ Z) (hw : w ∈ Z) (x y : Points) :
    groupKernel f (z * x) (w * y) = groupKernel f x y ∧
    borelKernel f (z * x) (w * y) = borelKernel f x y := by
  constructor
  · apply tsum_congr
    intro p
    simpa only [one_mul] using average_central f ht z w hz hw x p.val 1 y
  · rw [borelKernel_eq, borelKernel_eq]
    apply integral_congr_ae
    filter_upwards with q
    exact tsum_congr fun p => average_central f ht z w hz hw x p.val (q.out : N).val y

end Kernels

/-- For a sum independent of every section, a change at just one index
forces equality of the two possible summands at that index. -/
private theorem fibre_eq {A B : Type} (π : A → B) (hπ : Function.Surjective π)
    (v : A → ℂ) (s : ℂ) (h : ∀ r : B → A, (∀ c, π (r c) = c) → HasSum (fun c => v (r c)) s)
    (a b : A) (hab : π a = π b) : v a = v b := by
  classical
  choose r hr using hπ
  have aux (x : A) : v x = v (r (π x)) := by
    have hr' : ∀ c, π (Function.update r (π x) x c) = c := by
      intro c
      by_cases hc : c = π x
      · simp [hc]
      · rw [Function.update_of_ne hc, hr]
    have h' := h _ hr'
    have he : (fun c => v (Function.update r (π x) x c)) =
        Function.update (fun c => v (r c)) (π x) (v x) := by
      funext c
      by_cases hc : c = π x <;> simp [hc]
    rw [he] at h'
    have hu := ((h r hr).update (π x) (v x)).unique h'
    exact sub_eq_zero.mp (add_right_cancel (hu.trans (zero_add s).symm))
  exact (aux a).trans ((congrArg (v ∘ r) hab).trans (aux b).symm)

section Invariance

variable (hc : CutoffStatement)
    (hs : ∀ f : Points → ℂ, Continuous f → HasCompactSupport f → ∀ t : ℝ,
      ∀ r : X → principal, (∀ c, LeftCosetSpace.mk (borel.subgroupOf principal) (r c) = c) →
        ∀ x, HasSum (fun c => let y := (r c).val * x
                              cutoff t y * borelKernel f y y)
          (parabolicDiagonal principal borel (cutoff t) (borelKernel f) x))
include hc hs

private theorem borel_diagonal (f : Points → ℂ) (hf : Continuous f) (hcf : HasCompactSupport f)
    (b : borel) (x : Points) : borelKernel f (b.val * x) (b.val * x) = borelKernel f x x := by
  let t := rootHeight x - 1
  have ht : t < rootHeight x := sub_lt_self _ zero_lt_one
  let b' : principal := ⟨b.val, hc.1 b.property⟩
  let P := borel.subgroupOf principal
  have hb : LeftCosetSpace.mk P b' = LeftCosetSpace.mk P 1 := by
    rw [LeftCosetSpace.mk_eq_mk_iff, one_mul]
    exact P.inv_mem (show b' ∈ P from b.property)
  have h := fibre_eq (LeftCosetSpace.mk P) (LeftCosetSpace.mk_surjective P)
    (fun g : principal => cutoff t (g.val * x) * borelKernel f (g.val * x) (g.val * x)) _
    (fun r hr => hs f hf hcf t r hr x) b' 1 hb
  simpa only [b', OneMemClass.coe_one, one_mul, cutoff, hc.2.2.2.1 b.val b.property x,
    ite_eq_left ht] using h

private theorem borel_translate (f : Points → ℂ) (hf : Continuous f) (hcf : HasCompactSupport f)
    (a b : borel) (x y : Points) : borelKernel f (a.val * x) (b.val * y) = borelKernel f x y := by
  let w := x⁻¹ * y
  have h := borel_diagonal hc hs (fun g => f (g * w)) (hf.comp (Homeomorph.mulRight w).continuous)
    (hcf.comp_homeomorph (Homeomorph.mulRight w)) b x
  rw [borel_right_test, borel_right_test, mul_assoc, show x * w = y by simp [w], borel_left] at h
  rw [borel_left, h]

end Invariance

private theorem principal_cosets : Subsingleton (LeftCosetSpace (principal.subgroupOf principal)) := by
  constructor
  intro c d
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective _ c
  obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective _ d
  exact (LeftCosetSpace.mk_eq_mk_iff _ _ _).mpr (y * x⁻¹).property

private theorem principal_diagonal (K : Points → Points → ℂ)
    (hK : ∀ a ∈ principal, ∀ x, K (a * x) (a * x) = K x x) (x : Points) :
    parabolicDiagonal principal principal (fun _ => 1) K x = K x x := by
  let c := LeftCosetSpace.mk (principal.subgroupOf principal) 1
  unfold parabolicDiagonal
  rw [tsum_eq_single c (fun d hd => (hd (principal_cosets.elim d c)).elim)]
  exact (one_mul _).trans (hK _ (c.out : principal).property x)

/-- The full group uses a constant cutoff and a singleton coset space.
The only other term is the Borel, with sign minus. -/
private theorem two_terms (hd : DiagonalDescentStatement) (hc : CutoffStatement)
    (K L : Points → Points → ℂ) (hK : Continuous (Function.uncurry K))
    (hL : Continuous (Function.uncurry L))
    (hΓ : ∀ a ∈ principal, ∀ x, K (a * x) (a * x) = K x x)
    (hB : ∀ a ∈ borel, ∀ x, L (a * x) (a * x) = L x x)
    (hz : ∀ z ∈ Z, ∀ x, K (z * x) (z * x) = K x x ∧ L (z * x) (z * x) = L x x)
    (t : ℝ) :
    let k := fun x => K x x - parabolicDiagonal principal borel (cutoff t) L x
    let kQ := fun q : RestrictionSplitCentre.CanonicalQuotient ℚ group => k (q.out : Points)
    (∀ r : X → principal, (∀ c, LeftCosetSpace.mk (borel.subgroupOf principal) (r c) = c) →
      ∀ x, HasSum (fun c => let y := (r c).val * x
                            cutoff t y * L y y) (parabolicDiagonal principal borel (cutoff t) L x)) ∧
    ArthurTruncation.IsLocallyBoundedInvariant H k ∧ Measurable kQ ∧
    ∀ x, kQ (LeftCosetSpace.mk H x) = k x := by
  let P : Bool → Subgroup Points := fun i => if i then principal else borel
  let d : Bool → ℕ := fun i => if i then 0 else 1
  let c : Bool → Points → ℂ := fun i => if i then fun _ => 1 else cutoff t
  let M : Bool → Points → Points → ℂ := fun i => if i then K else L
  have hp : ∀ i, P i ≤ principal := by
    rintro (_ | _)
    · exact hc.1
    · exact le_rfl
  have hcut : ∀ i, ArthurTruncation.IsLocallyBoundedInvariant (P i) (c i) := by
    rintro (_ | _)
    · exact hc.2.2.2.2.2.1 t
    · exact ⟨measurable_const, fun _ _ => ⟨‖(1 : ℂ)‖, fun _ _ => le_rfl⟩, fun _ _ _ => rfl⟩
  have hcont : ∀ i, Continuous (Function.uncurry (M i)) := by
    rintro (_ | _)
    · exact hL
    · exact hK
  have hinv : ∀ i, ∀ a ∈ P i, ∀ x, M i (a * x) (a * x) = M i x x := by
    rintro (_ | _)
    · exact hB
    · exact hΓ
  have hcent : ∀ i, ∀ z ∈ Z, ∀ x, c i (z * x) = c i x ∧ M i (z * x) (z * x) = M i x x := by
    rintro (_ | _) z h x
    · refine ⟨?_, (hz z h x).2⟩
      change cutoff t (z * x) = cutoff t x
      simp only [cutoff, hc.2.2.2.2.1 z h x]
    · exact ⟨rfl, (hz z h x).1⟩
  have hfin : ∀ i, ∀ C : Set Points, IsCompact C →
      {q : LeftCosetSpace ((P i).subgroupOf principal) |
        ∃ x ∈ C, c i ((q.out : principal).val * x) ≠ 0}.Finite := by
    rintro (_ | _) C hC
    · exact (hc.2.2.2.2.2.2 C hC).2 t
    · let : Subsingleton (LeftCosetSpace ((P true).subgroupOf principal)) := principal_cosets
      exact Set.Finite.of_subsingleton _
  have he : modifiedDiagonal principal P d c M =
      fun x => K x x - parabolicDiagonal principal borel (cutoff t) L x := by
    funext x
    simp [modifiedDiagonal, P, c, M, d, principal_diagonal K hΓ, sub_eq_add_neg]
  obtain ⟨hr, hk⟩ := hd (F := ℚ) (G := group) (isConnectedReductive_generalLinear ℚ (Fin 2))
    P d c M hp hcut hcont hinv hcent hfin
  rw [he] at hk
  exact ⟨hr false, hk⟩

private theorem continuous_comparison (σ : Points ≃ₜ* Points) (ω : Points →* Circle)
    (hω : Continuous ω) (K L : Points → Points → ℂ)
    (h : ∀ x y, K x y = (ω y : ℂ) * L x (σ y)) (hL : Continuous (Function.uncurry L)) :
    Continuous (Function.uncurry K) := by
  have hc : Continuous (fun y => (ω y : ℂ)) := continuous_subtype_val.comp hω
  have he : Function.uncurry K = fun p : Points × Points =>
      (ω p.2 : ℂ) * Function.uncurry L (p.1, σ p.2) := funext fun p => h _ _
  rw [he]
  exact (hc.comp continuous_snd).mul (hL.comp (continuous_fst.prodMk (σ.continuous.comp continuous_snd)))

/-- Pinning, two-variable comparison and descent for the rank-one signed sum. -/
theorem pinnedStatement : PinnedStatement := by
  intro ha hp hd hc hs
  have hOrd := (hs ha hp hd hc).2
  refine ⟨isPinned_pinnedIso _ _, pinned_ne_refl, pinned_centre, trivial_twist, ?_⟩
  intro θ hθ
  let σ := adelicPointsIso ℚ θ
  have hn : ∀ n : N, σ n.val = n.val := by
    rcases hθ with rfl | rfl
    · exact fun n => adelic_refl n.val
    · exact pinned_radical
  have hu : ∀ u, σ (ray u) = ray u := by
    rcases hθ with rfl | rfl
    · exact fun u => adelic_refl (ray u)
    · exact pinned_ray
  have htri : ∀ b : Points, (E b).val 1 0 = 0 → (E (σ b)).val 1 0 = 0 := by
    intro b hb
    dsimp only [σ]
    rcases hθ with rfl | rfl
    · rwa [adelic_refl]
    · rw [adelic_pinned, pinnedMatrix_two, hb, mul_zero]
  have hrat : ∀ g ∈ principal, σ g ∈ principal := by
    intro g hg
    dsimp only [σ]
    rcases hθ with rfl | rfl
    · rwa [adelic_refl]
    · obtain ⟨g', he, _⟩ := pinned_principal ⟨g, hg⟩
      exact he ▸ g'.property
  have hbor : ∀ g ∈ borel, σ g ∈ borel := by
    rcases hθ with rfl | rfl
    · exact fun g hg => (adelic_refl g).symm ▸ hg
    · exact pinned_borel hc
  have hcen : ∀ z ∈ Z, σ z ∈ Z := by
    intro z hz
    dsimp only [σ]
    rcases hθ with rfl | rfl
    · rwa [adelic_refl]
    · rw [pinned_centre z hz]
      exact (Z).inv_mem hz
  refine ⟨hn, hu, siegel_image σ hu htri, ?_⟩
  intro ω hω hωΓ hωZ f hf hcf
  have hG := twistedGroupKernel_eq θ ω f
  have hB := twistedBorelKernel_eq θ ω f hn
  refine ⟨fun x y => ⟨hG x y, hB x y⟩, ?_⟩
  have ht : KernelTest (F := ℚ) (G := group) 1 (average f) :=
    ((ha (F := ℚ) (G := group) (isConnectedReductive_generalLinear ℚ (Fin 2))
      (tsupport f) hcf).2.2 f hf (subset_tsupport f)).2.1
  have hK := continuous_comparison σ ω hω _ _ hG (hOrd f hf hcf).1
  have hL := continuous_comparison σ ω hω _ _ hB (hOrd f hf hcf).2.1
  refine fun t => two_terms hd hc _ _ hK hL ?_ ?_ ?_ t
  · intro a h x
    rw [hG, hG, map_mul, hωΓ a h, one_mul, map_mul]
    exact congrArg ((ω x : ℂ) * ·) (rational_sum_translate f principal
      ⟨a, h⟩ ⟨σ a, hrat a h⟩ x (σ x))
  · intro b h x
    rw [hB, hB, map_mul, hωΓ b (hc.1 h), one_mul, map_mul]
    exact congrArg ((ω x : ℂ) * ·) (borel_translate hc
      (fun f' hf' hcf' t' => ((hOrd f' hf' hcf').2.2.2 t').1)
      f hf hcf ⟨b, h⟩ ⟨σ b, hbor b h⟩ x (σ x))
  · intro z h x
    have hz := central_kernels f ht z (σ z) h (hcen z h) x (σ x)
    rw [hG, hG, hB, hB, map_mul, hωZ z h, one_mul, map_mul]
    exact ⟨congrArg ((ω x : ℂ) * ·) hz.1, congrArg ((ω x : ℂ) * ·) hz.2⟩

end Langlands.TraceFormula.GeometricKernel.GLTwo

import Langlands.TraceFormula.GeometricKernel.OrbitPairingProof
import Langlands.TraceFormula.TwistedParabolic.ConeDescent

/-! # Pairing the mixed cone coefficients below a twisted parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global TwistedParabolic
  OrbitCones ConeMatrices OrbitPairingProof

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "R" => roots b.perm
local notation "W" => orbitWeight hG hi D b.perm
local notation "πₐ" => ArthurRelative.levelProjection hG hi ν D
local notation "L₀" => fixedLevel hG hi hν D b
local notation "B₀" => dual hG hi hν D b

/-- Ordinary root cutoff from `Q` to `I`, times the signed orbit dual cutoff from `I` to `J`. -/
def intervalCoefficient (Q : Finset (characterLattice T)) (I J : Index b.perm) (v : V T) : ℤ :=
  if (Q : Set (characterLattice T)) ⊆ R I then
    ArthurRelative.tau hG hi ν D Q (R I) v * B₀ v I J
  else 0

local notation "a₀" => intervalCoefficient hG hi hν D b

theorem intervalCoefficient_top (Q : Finset (characterLattice T)) (I : Index b.perm) (v : V T) :
    a₀ Q I Set.univ v = (-1 : ℤ) ^ exponent b.perm I * relativeCoefficient hG hi D b Q I v := by
  rw [intervalCoefficient, dual_top, relativeCoefficient]
  split <;> ring

theorem norm_intervalCoefficient_le (Q : Finset (characterLattice T)) (I J : Index b.perm) (v : V T) :
    ‖(a₀ Q I J v : ℂ)‖ ≤ 1 := by
  let := orbitFintype hG hi b
  unfold intervalCoefficient
  by_cases h : I ⊆ J
  · rw [dual, signedDual_apply _ h]
    simp only [weightTest, Finset.prod_boole]
    unfold ArthurRelative.tau ArthurCombinatorics.tau
    split_ifs <;> simp
  · simp only [dual, signedDual, transition_of_not_subset _ _ h, mul_zero, ite_self,
      Int.cast_zero, norm_zero, zero_le_one]

theorem intervalCoefficient_active {Q : Finset (characterLattice T)} {I J : Index b.perm}
    {v : V T} (ha : a₀ Q I J v ≠ 0) :
    (Q : Set (characterLattice T)) ⊆ R I ∧ I ⊆ J ∧
    (∀ β ∈ R I \ (Q : Set (characterLattice T)), 0 < eval T β (πₐ Q v)) ∧
    ∀ o, o ∉ I → W o (L₀ J v) ≤ W o v := by
  have hQ : (Q : Set (characterLattice T)) ⊆ R I := by
    by_contra h
    exact ha (ite_eq_right h)
  rw [intervalCoefficient, ite_eq_left hQ,
    ArthurRelative.tau_eq hG hi D _ (roots_subset b.perm I)] at ha
  have hd := right_ne_zero_of_mul ha
  refine ⟨hQ, ?_, ?_, dual_weight_le hG hi hν D b v hd⟩
  · let := orbitFintype hG hi b
    exact by_contra fun h => hd (transition_of_not_subset _ _ h)
  · by_contra h
    exact left_ne_zero_of_mul ha (ite_eq_right h)

theorem dual_insert_neg {I J : Index b.perm} {v : V T} {o : Orbit b.perm}
    (ho : o ∉ I) (hoJ : o ∈ J) (hw : W o (L₀ J v) < W o v) :
    B₀ v I J = - B₀ v (insert o I) J := by
  let := orbitFintype hG hi b
  by_cases h : I ⊆ J
  · have h' := Set.insert_subset hoJ h
    have he : (J \ I).toFinset = insert o (J \ insert o I).toFinset := by
      ext u
      by_cases hu : u = o
      · simp [hu,ho,hoJ]
      · simp [hu]
    have hw' : weightTest hG hi hν D b v J o = 1 := by
      apply ite_eq_left
      have hv : W o (fixedHeight hG hi hν D b v) = W o v :=
        congrFun (project_fixedHeight hG hi hν D b v) ⟨o,by simp⟩
      unfold weightValue
      rw [map_sub, hv]
      exact sub_pos.mpr hw
    rw [dual, signedDual, transition_apply _ _ h, transition_apply _ _ h', he,
      Finset.prod_insert (by simp), hw']
    simp only [Pi.zero_apply, zero_sub, neg_one_mul]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext
    simp
  · have h' : ¬ insert o I ⊆ J := fun he => h ((Set.subset_insert _ _).trans he)
    rw [dual, signedDual, transition_of_not_subset _ _ h, transition_of_not_subset _ _ h', neg_zero]

theorem intervalCoefficient_insert {Q : Finset (characterLattice T)} {I J : Index b.perm}
    {v : V T} {o : Orbit b.perm} (ho : o ∉ I) (hoJ : o ∈ J)
    (hdisj : Disjoint (Q : Set (characterLattice T)) (R {o}))
    (hroots : ∀ β ∈ R {o}, 0 < eval T β (πₐ Q v)) (hw : W o (L₀ J v) < W o v) :
    a₀ Q I J v = -a₀ Q (insert o I) J v := by
  have hr := roots_insert b o I
  have hQ : (Q : Set (characterLattice T)) ⊆ R (insert o I) ↔
      (Q : Set (characterLattice T)) ⊆ R I := by
    rw [hr]
    exact ⟨fun h x hx => (h hx).resolve_left (Set.disjoint_left.mp hdisj hx),
      fun h x hx => Or.inr (h hx)⟩
  unfold intervalCoefficient
  by_cases hQI : (Q : Set (characterLattice T)) ⊆ R I
  · rw [ite_eq_left hQI, ite_eq_left (hQ.mpr hQI), dual_insert_neg hG hi hν D b ho hoJ hw,
      mul_neg]
    congr 2
    rw [ArthurRelative.tau_eq hG hi D _ (roots_subset b.perm I),
      ArthurRelative.tau_eq hG hi D _ (roots_subset b.perm (insert o I)), hr]
    refine if_congr ⟨fun h x hx => ?_, fun h x hx => h x ⟨Or.inr hx.1, hx.2⟩⟩ rfl rfl
    exact hx.1.elim (hroots x) fun hx' => h x ⟨hx',hx.2⟩
  · rw [ite_eq_right hQI, ite_eq_right (mt hQ.mp hQI), neg_zero]

/-- On a bounded set of upper fixed heights, the signed coefficients either
occur at bounded heights or pair with opposite signs along a large orbit in `J`. -/
theorem intervalPairing (T₁ p : V T) (C : ℝ) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ d t₀ : ℝ, ∃ B : ℝ, 0 < B ∧
    ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ Δ →
    ∀ (J : Index b.perm) (H : V T), (∀ α ∈ Q, 0 < eval T α (H - T₁)) →
    (∀ α ∈ Q, ArthurRelative.weight hG hi ν D Q α (H - p) ≤ 0) →
    (∀ o, |W o (L₀ J (H - p))| ≤ C) →
    let a := fun I => a₀ Q I J (H - p)
    (∀ I, a I ≠ 0 → ∀ α ∈ R I, -r ≤ eval T α H) ∧
    ((∀ α : Δ, |eval T α.val H - eval T (b.perm α).val H| ≤ d) →
      (∃ I, a I ≠ 0) →
      (∀ α ∈ Δ, |eval T α H| ≤ B) ∨
      ∃ (o : Orbit b.perm) (t : ℝ), o ∈ J ∧ max 1 t₀ ≤ t ∧
        Disjoint (Q : Set (characterLattice T)) (R {o}) ∧
        (∀ α ∈ R {o}, t ≤ eval T α H) ∧
        (∀ α ∈ Δ, |eval T α H| ≤ B * t) ∧
        ∀ I : Index b.perm, o ∉ I → a I = -a (insert o I)) := by
  refine ⟨size hG hi ν T₁ + size hG hi ν p + 1, ?_, fun d t₀ => ?_⟩
  · have := size_nonneg hG hi (ν := ν) T₁
    have := size_nonneg hG hi (ν := ν) p
    linarith
  obtain ⟨B,hB,h⟩ := large_orbit hG hi hν D b T₁ p d t₀ C hC
  refine ⟨B,hB,fun Q hQ J H hT hw hL => ?_⟩
  constructor
  · exact fun I hI α hα => levi_root_lower hG hi hν D b hT hw
      (intervalCoefficient_active hG hi hν D b hI).2.2.1 hα
  rintro hd ⟨I,hI⟩
  obtain ⟨_,_,hτ,hW⟩ := intervalCoefficient_active hG hi hν D b hI
  rcases h Q hQ H hT hw hd ⟨I,hτ,fun o ho => (abs_le.mp (hL o)).1.trans (hW o ho)⟩ with
    hs | ⟨o,t,ht,hdisj,horb,hsize,hroots,hwo⟩
  · exact Or.inl hs
  have hlt := lt_of_le_of_lt (abs_le.mp (hL o)).2 hwo
  have hoJ : o ∈ J := by
    by_contra ho
    have he : W o (L₀ J (H - p)) = W o (H - p) :=
      congrFun (project_fixedLevel hG hi hν D b J (H - p)) ⟨o,ho⟩
    exact hlt.ne he
  exact Or.inr ⟨o,t,hoJ,ht,hdisj,horb,hsize,
    fun _ ho => intervalCoefficient_insert hG hi hν D b ho hoJ hdisj hroots hlt⟩

end Langlands.TraceFormula.GeometricKernel.Adelic

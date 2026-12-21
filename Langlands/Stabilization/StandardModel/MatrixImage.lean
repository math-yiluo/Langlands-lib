import Langlands.Stabilization.StandardModel.MatrixLocus
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # Images of regular homomorphisms of complex matrix groups -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter MvPolynomial Topology

variable {ι κ : Type}

private def point (v : ι → ℂ) : PrimeSpectrum (MvPolynomial ι ℂ) :=
  ⟨vanishingIdeal ℂ {v}, inferInstance⟩

private theorem point_mem (v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    p ∈ (point v).asIdeal ↔ aeval v p = 0 := mem_vanishingIdeal_singleton_iff v p

private theorem point_image [Finite ι] (S : Set (ι → ℂ))
    (hs : zeroLocus ℂ (vanishingIdeal ℂ S) = S) (F : κ → MvPolynomial ι ℂ) (v : κ → ℂ) :
    point v ∈ PrimeSpectrum.comap (bind₁ F).toRingHom ''
      PrimeSpectrum.zeroLocus (vanishingIdeal ℂ S : Set _) ↔
    ∃ w ∈ S, (fun i => aeval w (F i)) = v := by
  constructor
  · rintro ⟨P, hp, he⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
    obtain ⟨w, hw⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    rw [hw] at hle
    refine ⟨w, ?_, ?_⟩
    · rw [← hs]
      exact fun p h => (point_mem w p).mp (hle (hp h))
    funext i
    have hm : X i - C (v i) ∈ (PrimeSpectrum.comap (bind₁ F).toRingHom P).asIdeal := by
      rw [he, point_mem]
      simp
    have h := (point_mem w (bind₁ F (X i - C (v i)))).mp (hle hm)
    simpa [aeval_bind₁, sub_eq_zero] using h
  · rintro ⟨w, hw, rfl⟩
    refine ⟨point w, fun p hp => (point_mem w p).mpr (hp w hw), ?_⟩
    apply PrimeSpectrum.ext
    ext p
    change bind₁ F p ∈ (point w).asIdeal ↔ _
    rw [point_mem, point_mem, aeval_bind₁]

private theorem constructible_image [Finite ι] [Finite κ] (S : Set (ι → ℂ))
    (F : κ → MvPolynomial ι ℂ) :
    IsConstructible (PrimeSpectrum.comap (bind₁ F).toRingHom ''
      PrimeSpectrum.zeroLocus (vanishingIdeal ℂ S : Set _)) := by
  apply PrimeSpectrum.isConstructible_comap_image
  · apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial κ ℂ))
    erw [(bind₁ F).comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  · apply IsConstructible.of_compl
    exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- A constructible set in matrix entries, restricted to invertible complex matrices. -/
def MatrixConstructible {n : ℕ} (S : Set (ComplexGL n)) : Prop :=
  ∃ U : Set (PrimeSpectrum (MvPolynomial (Fin n × Fin n) ℂ)), IsConstructible U ∧
    ∀ x : ComplexGL n, point (fun ij => x.val ij.1 ij.2) ∈ U ↔ x ∈ S

variable {n m : ℕ} {G : Subgroup (ComplexGL n)}

theorem Algebraic.constructible_range (ha : Algebraic G) (f : G →* ComplexGL m)
    (hf : ∀ i j, MatrixRegular G (fun x => (f x).val i j)) :
    MatrixConstructible (f.range : Set (ComplexGL m)) := by
  choose p hp using hf
  let F := fun ij : Fin m × Fin m => p ij.1 ij.2
  refine ⟨_, constructible_image (matrixLocus (G : Set (ComplexGL n))) F, fun x => ?_⟩
  rw [point_image _ ha.locus]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
    exact ⟨⟨y, hy⟩, Units.ext (Matrix.ext fun i j =>
      (hp i j ⟨y, hy⟩).symm.trans (congrFun he (i, j)))⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨y.val, y.property, rfl⟩, funext fun ij => hp ij.1 ij.2 y⟩

private theorem uniform_piece {U : Set (PrimeSpectrum (MvPolynomial ι ℂ))}
    (hu : IsConstructible U) (A : Set (ι → ℂ)) (ha : A.Nonempty) :
    ∃ (p : MvPolynomial ι ℂ) (a : ι → ℂ), a ∈ A ∧ aeval a p ≠ 0 ∧
      ∀ v ∈ A, aeval v p ≠ 0 → (point v ∈ U ↔ point a ∈ U) := by
  induction hu using IsConstructible.empty_union_induction generalizing A with
  | open_retrocompact U ho _ =>
    by_cases h : ∃ a ∈ A, point a ∈ U
    · obtain ⟨a, ha', hau⟩ := h
      obtain ⟨_, ⟨p, rfl⟩, hp, hpu⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho _ hau
      exact ⟨p, a, ha', fun he => hp ((point_mem a p).mpr he), fun v _ hv =>
        iff_of_true (hpu (show point v ∈ PrimeSpectrum.basicOpen p from
          fun hm => hv ((point_mem v p).mp hm))) hau⟩
    · obtain ⟨a, ha'⟩ := ha
      exact ⟨1, a, ha', by simp, fun v hv _ => iff_of_false
        (fun hm => h ⟨v, hv, hm⟩) (fun hm => h ⟨a, ha', hm⟩)⟩
  | union S _ T _ ih jh =>
    obtain ⟨p, a, ha', hap, hps⟩ := ih A ha
    obtain ⟨q, b, ⟨hb, hbp⟩, hbq, hqt⟩ := jh {v ∈ A | aeval v p ≠ 0} ⟨a, ha', hap⟩
    refine ⟨p * q, b, hb, by rw [map_mul]; exact mul_ne_zero hbp hbq, ?_⟩
    intro v hv h
    rw [map_mul, mul_ne_zero_iff] at h
    exact or_congr ((hps v hv h.1).trans (hps b hb hbp).symm) (hqt v ⟨hv, h.1⟩ h.2)
  | compl S _ ih =>
    obtain ⟨p, a, ha', hap, hps⟩ := ih A ha
    exact ⟨p, a, ha', hap, fun v hv hp => not_congr (hps v hv hp)⟩

private def entries (x : ComplexGL n) (ij : Fin n × Fin n) : ℂ := x.val ij.1 ij.2

private theorem translate_entries (a b : ComplexGL n) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    ∃ q : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ x, aeval (entries x) q = aeval (entries (a * x * b)) p := by
  let F : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℂ := fun ij =>
    ∑ k, (∑ j, C (a.val ij.1 j) * X (j, k)) * C (b.val k ij.2)
  refine ⟨bind₁ F p, fun x => ?_⟩
  rw [aeval_bind₁]
  congr 2
  funext ⟨i, j⟩
  simp [F, entries, Matrix.mul_apply]

private def cosetEntries (G : Subgroup (ComplexGL n)) (y : ComplexGL n) :
    Set (Fin n × Fin n → ℂ) := {v | ∃ z ∈ G, entries (y * z) = v}

private theorem equal_ideals (x : ComplexGL n)
    (hx : ∀ p : MvPolynomial (Fin n × Fin n) ℂ,
      (∀ z ∈ G, aeval (entries z) p = 0) → aeval (entries x) p = 0) :
    vanishingIdeal ℂ (cosetEntries G 1) = vanishingIdeal ℂ (cosetEntries G x) := by
  let I := fun y : ComplexGL n => vanishingIdeal ℂ (cosetEntries G y)
  have le (y : ComplexGL n) : I y ≤ I (y * x) := by
    rintro p hp _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq⟩ := translate_entries y z p
    rw [← hq]
    apply hx
    intro w hw
    rw [hq, mul_assoc]
    exact hp _ ⟨w * z, G.mul_mem hw hz, rfl⟩
  obtain ⟨_, ⟨y, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial (Fin n × Fin n) ℂ) (MvPolynomial (Fin n × Fin n) ℂ))
    (Set.range I) ⟨I 1, 1, rfl⟩
  have he : I (y * x) ≤ I y :=
    Classical.byContradiction fun h => hmax _ ⟨y * x, rfl⟩ (lt_of_le_not_ge (le y) h)
  refine le_antisymm (by simpa using le 1) ?_
  rintro p hp _ ⟨z, hz, rfl⟩
  obtain ⟨q, hq⟩ := translate_entries y⁻¹ 1 p
  have hqy : q ∈ I (y * x) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hq, mul_one, mul_assoc y, inv_mul_cancel_left]
    exact hp _ ⟨u, hu, rfl⟩
  have h := he hqy _ ⟨z, hz, rfl⟩
  simpa [hq] using h

/-- A constructible subgroup is algebraic. The two translates used in the proof
    have the same ideal, so every nonempty relatively basic open meets both. -/
theorem MatrixConstructible.algebraic (hG : MatrixConstructible (G : Set (ComplexGL n))) :
    Algebraic G := by
  obtain ⟨U, hu, hm⟩ := hG
  intro x hx
  have he := equal_ideals (G := G) x hx
  obtain ⟨p, a, ha, hap, hs⟩ := uniform_piece hu (cosetEntries G 1 ∪ cosetEntries G x)
    ⟨_, Or.inl ⟨1, G.one_mem, rfl⟩⟩
  have hn : p ∉ vanishingIdeal ℂ (cosetEntries G 1) := by
    intro h
    rcases ha with ha | ha
    · exact hap (h a ha)
    · rw [he] at h
      exact hap (h a ha)
  have meet (y : ComplexGL n) (hy : p ∉ vanishingIdeal ℂ (cosetEntries G y)) :
      ∃ z ∈ G, aeval (entries (y * z)) p ≠ 0 := by
    by_contra! h
    apply hy
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  obtain ⟨z, hz, hpz⟩ := meet 1 hn
  rw [he] at hn
  obtain ⟨w, hw, hpw⟩ := meet x hn
  have h₁ := hs _ (Or.inl ⟨z, hz, rfl⟩) hpz
  have h₂ := hs _ (Or.inr ⟨w, hw, rfl⟩) hpw
  have hmem := (hm (x * w)).mp (h₂.mpr (h₁.mp ((hm (1 * z)).mpr (by simpa using hz))))
  exact (G.mul_mem_cancel_right hw).mp hmem

/-- The image of an algebraic matrix group under a regular homomorphism is algebraic. -/
theorem Algebraic.range (ha : Algebraic G) (f : G →* ComplexGL m)
    (hf : ∀ i j, MatrixRegular G (fun x => (f x).val i j)) : Algebraic f.range :=
  (ha.constructible_range f hf).algebraic

end Langlands.Stabilization.StandardModel

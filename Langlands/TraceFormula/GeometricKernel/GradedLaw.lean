import Langlands.TraceFormula.GeometricKernel.GradedDilation
import Langlands.TraceFormula.GeometricKernel.GradedHaar

/-! # Haar transport for a group law in graded coordinates -/

noncomputable section

open CategoryTheory Matrix MeasureTheory MeasureTheory.Measure Langlands.Global
open scoped Classical NNReal

universe u

namespace Langlands.TraceFormula.GeometricKernel.GradedPolynomial

variable {ι k : Type u} [Field k] {d : ι → ℕ}

/-- A natural binary operation homogeneous under dilation. The group identities
will be used only after identifying the operation with multiplication. -/
structure GradedLaw (k ι : Type u) [Field k] (d : ι → ℕ) where
  mul : ∀ A : CommAlgCat.{u} (CommRingCat.of k), (ι → A) → (ι → A) → (ι → A)
  natural : ∀ {A B : CommAlgCat.{u} (CommRingCat.of k)} (f : A ⟶ B) (x y : ι → A),
    mul B (fun i => f.hom (x i)) (fun i => f.hom (y i)) = fun i => f.hom (mul A x y i)
  scale : ∀ (A : CommAlgCat.{u} (CommRingCat.of k)) (x y : ι → A),
    mul A (dilate d x) (dilate d y) = dilate d (mul A x y)

namespace GradedLaw

variable (L : GradedLaw k ι d) (hd : ∀ i, 0 < d i)

/-- The two-input map retaining the first coordinate and multiplying in the second. -/
def shear : DilationMap k (ι ⊕ ι) (Sum.elim d d) where
  op A x := Sum.elim (x ∘ Sum.inl) (L.mul A (x ∘ Sum.inl) (x ∘ Sum.inr))
  natural := by
    intro A B f x
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (L.natural f (x ∘ Sum.inl) (x ∘ Sum.inr)) i
  scale := by
    intro A x
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (L.scale A (x ∘ Sum.inl) (x ∘ Sum.inr)) i

private theorem difference {J : Type*} [Fintype J] {A : Type*} [CommRing A] [Algebra k A]
    (P : GradedPolynomial k J) (x y : J → A) (i : J)
    (h : ∀ j, P.weight j < P.weight i → x j = y j) :
    P.apply x i - P.apply y i = (P.linear.map (algebraMap k A) *ᵥ (x - y)) i := by
  have ht := P.triangular x y i h
  rw [mulVec_sub, Pi.sub_apply, sub_eq_iff_eq_add.mp ht]
  abel

variable [Fintype ι]

include hd in
theorem translate_congr [CharZero k] (A : CommAlgCat.{u} (CommRingCat.of k))
    (e : ι → A) (he : ∀ y, L.mul A e y = y) (a : ι → A) (i : ι) (x y : ι → A)
    (h : ∀ j, d j < d i → x j = y j) : L.mul A a x i - x i = L.mul A a y i - y i := by
  let P := L.shear.graded (show ∀ j, 0 < Sum.elim d d j from Sum.rec hd hd)
  have hs (a z : ι → A) : P.apply (Sum.elim a z) (Sum.inr i) = L.mul A a z i :=
    congrFun (L.shear.graded_apply _ A (Sum.elim a z)) (Sum.inr i)
  have hdif (a : ι → A) := difference P (Sum.elim a x) (Sum.elim a y) (Sum.inr i)
    (by rintro (j|j) hj; exact rfl; exact h j hj)
  have heq : Sum.elim a x - Sum.elim a y = Sum.elim e x - Sum.elim e y := by
    funext j
    cases j <;> simp
  have ht := hdif a
  rw [heq, ← hdif e, hs, hs, hs, hs, he, he] at ht
  rw [sub_eq_iff_eq_add.mp ht]
  abel

section Haar

variable [NumberField k] {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

private local instance : MeasurableSpace (Adeles k) := borel _
private local instance : BorelSpace (Adeles k) := ⟨rfl⟩
private local instance : T2Space (Adeles k) := adeles_t2Space k
private local instance : LocallyCompactSpace (Adeles k) := adeles_locallyCompactSpace k
private local instance : SecondCountableTopology (Adeles k) := adeles_secondCountableTopology k

local notation "R" => CommRingCat.of k
local notation "B" => CommAlgCat.of R (Adeles k)

variable (Φ : H ≃ₜ (ι → Adeles k))
  (hmul : ∀ g h, Φ (g * h) = L.mul (CommAlgCat.of (CommRingCat.of k) (Adeles k)) (Φ g) (Φ h))

omit [LocallyCompactSpace H] in
include hd hmul in
theorem measurePreserving_left (g : H) (ν : Measure (Adeles k)) [ν.IsAddHaarMeasure] :
    MeasurePreserving (fun v => Φ (g * Φ.symm v))
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have hT : Measurable (fun v => Φ (g * Φ.symm v)) :=
    Φ.continuous.measurable.comp ((measurable_const_mul g).comp Φ.symm.continuous.measurable)
  have h1 : ∀ y, L.mul B (Φ 1) y = y := by
    intro y
    obtain ⟨z, rfl⟩ := Φ.surjective y
    rw [← hmul, one_mul]
  have h := HarmonicAnalysis.measurePreserving_finiteTriangularTranslation (fun _ : ι => ν) d
    (fun v i => Φ (g * Φ.symm v) i - v i) (hT.sub measurable_id) (by
      intro i x y hxy
      rw [hmul, hmul, Φ.apply_symm_apply, Φ.apply_symm_apply]
      exact L.translate_congr hd B (Φ 1) h1 (Φ g) i x y hxy)
  simpa only [sub_add_cancel] using h

set_option maxHeartbeats 800000 in
include hd hmul in
/-- An operation commuting with dilation, surjective over the field, preserves
Haar measure on a group presented in these graded coordinates. -/
theorem measurePreserving (T : DilationMap k ι d)
    (hs : Function.Surjective (T.op (CommAlgCat.of R k))) (f : H → H)
    (hf : ∀ x, Φ (f x) = T.op B (Φ x)) (μ : Measure H) [μ.IsHaarMeasure] :
    MeasurePreserving f μ μ := by
  let ν := (Measure.addHaar : Measure (Adeles k))
  let π := Measure.pi fun _ : ι => ν
  have : π.IsAddHaarMeasure := by
    unfold π ν
    infer_instance
  let lamH := π.map Φ.symm
  have hΦ := Φ.symm.continuous.measurable
  have hinv : IsMulLeftInvariant lamH := by
    constructor
    intro g
    have ht := L.measurePreserving_left hd Φ hmul g ν
    have he : (fun x => g * x) ∘ Φ.symm = Φ.symm ∘ fun v => Φ (g * Φ.symm v) := by
      funext v
      simp
    change Measure.map (fun x => g * x) (π.map Φ.symm) = π.map Φ.symm
    rw [Measure.map_map (measurable_const_mul g) hΦ, he, ← Measure.map_map hΦ ht.measurable]
    exact congrArg (Measure.map Φ.symm) ht.map_eq
  have : IsFiniteMeasureOnCompacts lamH := IsFiniteMeasureOnCompacts.map π Φ.symm
  have : IsOpenPosMeasure lamH := Φ.symm.continuous.isOpenPosMeasure_map Φ.symm.surjective
  have : lamH.IsHaarMeasure := { }
  have : SecondCountableTopology H := Φ.isEmbedding.secondCountableTopology
  have hsurj : Function.Surjective ((T.graded hd).apply (A := k)) := by
    rwa [show (T.graded hd).apply (A := k) = T.op (CommAlgCat.of R k) from
      funext (T.graded_apply hd (CommAlgCat.of R k))]
  have hT := (T.graded hd).measurePreserving_apply hsurj π
  have he : f = Φ.symm ∘ (T.graded hd).apply ∘ Φ := by
    funext x
    apply Φ.injective
    rw [Function.comp_apply, Φ.apply_symm_apply, Function.comp_apply, hf, T.graded_apply hd B]
  have hm : Measurable f := he.symm ▸ hΦ.comp (hT.measurable.comp Φ.continuous.measurable)
  have hmap : lamH.map f = lamH := by
    have hc : f ∘ Φ.symm = Φ.symm ∘ (T.graded hd).apply := by
      funext v
      simp [he]
    unfold lamH
    rw [Measure.map_map hm hΦ, hc, ← Measure.map_map hΦ hT.measurable, hT.map_eq]
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0, μ = c • lamH := ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  exact ⟨hm, by rw [hc, Measure.map_smul, hmap]; exact hm.aemeasurable⟩

end Haar
end GradedLaw
end Langlands.TraceFormula.GeometricKernel.GradedPolynomial

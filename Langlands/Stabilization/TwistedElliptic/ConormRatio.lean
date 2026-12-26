import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasure
import Langlands.Stabilization.TwistedElliptic.CharacterMatrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The split conorm Haar ratio as a character index -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Global.AdelicGroupPoints Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {I H : GroupScheme (Spec (CommRingCat.of F))}

/-- Character pullback for a map of positive split centres. The coordinate
maps specify integral bases and the evaluation equality tests the pullback
on actual adelic points. -/
structure ConormCharacters (φ : positiveCentre I → positiveCentre H) where
  pull : rationalCharacters H →+ rationalCharacters I
  injective : Function.Injective pull
  rank : ℕ
  coords : CharacterCoordinates (rationalCharacters H) (rationalCharacters I)
    (characterTorsion I) rank
  torsion : ∀ t : characterTorsion I, coords.target (0, t) = t.val
  evaluation : ∀ z : positiveCentre I, ∀ χ : rationalCharacters H,
    characterLog F H (φ z).val χ = characterLog F I z.val (pull χ)

namespace ConormCharacters

variable {φ : positiveCentre I → positiveCentre H} (C : ConormCharacters φ)

private def charH (j : Fin C.rank) := C.coords.source (Pi.single j 1)
private def charI (j : Fin C.rank) := C.coords.target (Pi.single j 1, 0)

private theorem free_torsion {X : Type*} [AddCommGroup X] {n : ℕ}
    (e : (Fin n → ℤ) ≃+ X) (T : AddSubgroup X) [Finite T] : Subsingleton T := by
  have hz (x : T) : x = 0 := by
    apply Subtype.ext
    apply e.symm.injective
    change e.symm x.val = e.symm 0
    rw [map_zero]
    apply (smul_eq_zero_iff_right (Nat.card_pos (α := T)).ne').mp
    rw [← map_nsmul, ← AddSubgroup.coe_nsmul, card_nsmul_eq_zero', AddSubgroup.coe_zero, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem basisH [Subsingleton (characterTorsion H)] : IsCharacterBasis C.charH := by
  have h (v : Fin C.rank → ℤ) : ∑ j, v j • C.charH j = C.coords.source v := by
    conv_rhs => rw [← CharacterCoordinates.expansion v]
    rw [map_sum]
    simp only [map_zsmul, charH]
  have he : (fun b : (Fin C.rank → ℤ) × characterTorsion H =>
      (∑ j, b.1 j • C.charH j) + b.2.val) = fun b => C.coords.source b.1 := by
    funext b
    rw [h, Subsingleton.elim b.2 0, AddSubgroup.coe_zero, add_zero]
  unfold IsCharacterBasis
  rw [he]
  exact ⟨fun _ _ e => Prod.ext (C.coords.source.injective e) (Subsingleton.elim _ _),
    fun x => ⟨(C.coords.source.symm x, 0), C.coords.source.apply_symm_apply _⟩⟩

private theorem split_add {X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]
    (e : X × T ≃+ Y) (x : X) (t : T) : e (x, 0) + e (0, t) = e (x, t) := by
  rw [← map_add]
  simp

private theorem basisI : IsCharacterBasis C.charI := by
  let e := C.coords.target.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  have h (v : Fin C.rank → ℤ) : ∑ j, v j • C.charI j = e v := by
    conv_rhs => rw [← CharacterCoordinates.expansion v]
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  have he : (fun b : (Fin C.rank → ℤ) × characterTorsion I =>
      (∑ j, b.1 j • C.charI j) + b.2.val) = fun b => C.coords.target b := by
    funext b
    rw [h, ← C.torsion b.2]
    change C.coords.target (b.1, 0) + C.coords.target (0, b.2) = _
    exact split_add C.coords.target b.1 b.2
  unfold IsCharacterBasis
  rw [he]
  exact C.coords.target.bijective

private def logs {G : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (χ : Fin n → rationalCharacters G) (z : positiveCentre G) : Fin n → ℝ :=
  fun j => characterLog F G z.val (χ j)

private theorem continuous_logs {G : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (χ : Fin n → rationalCharacters G) : Continuous (logs χ) :=
  continuous_pi fun j => (continuous_characterLog_eval F G (χ j)).comp continuous_subtype_val

private def fromCoordinates {X : Type*} [AddCommGroup X] {n : ℕ}
    (e : (Fin n → ℤ) ≃+ X) (v : Fin n → ℝ) : X →+ ℝ where
  toFun x := ∑ j, (e.symm x j : ℝ) * v j
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]

private theorem fromCoordinates_apply {X : Type*} [AddCommGroup X] {n : ℕ}
    (e : (Fin n → ℤ) ≃+ X) (v : Fin n → ℝ) (j : Fin n) :
    fromCoordinates e v (e (Pi.single j 1)) = v j := by
  simp [fromCoordinates, Pi.single_apply, ite_mul]

private theorem surjective_logs (hs : SplitCentreStatement.{u}) (hH : IsConnectedReductive H) :
    Function.Surjective (logs C.charH) := by
  intro v
  let t := fromCoordinates C.coords.source v
  obtain ⟨z, hz⟩ := (hs hH (Iso.refl H)).2.1.2 (t : RealCharacterDual F H)
  refine ⟨z, ?_⟩
  funext j
  change characterLog F H z.val (C.charH j) = _
  change characterLog F H z.val = _ at hz
  rw [hz]
  change t (C.charH j) = _
  exact fromCoordinates_apply C.coords.source v j

private def box (n : ℕ) := Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1)

private theorem box_measurable (n : ℕ) : MeasurableSet (box n) :=
  (measurableSet_pi (Set.to_countable _)).mpr (.inl fun _ _ => measurableSet_Ico)

private theorem box_interior (n : ℕ) : (interior (box n)).Nonempty := by
  let U := Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have ho : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have h : U ⊆ box n := fun _ hv i hi => Set.Ioo_subset_Ico_self (hv i hi)
  exact ⟨fun _ => 1/2, interior_maximal h ho (fun _ _ => by norm_num)⟩

private theorem preimage_box {G : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (χ : Fin n → rationalCharacters G) : logs χ ⁻¹' box n = logBox χ := by
  ext z
  simp only [Set.mem_preimage, box, Set.mem_pi, Set.mem_univ, forall_true_left]
  rfl

private theorem logs_haar (hs : SplitCentreStatement.{u}) (hH : IsConnectedReductive H)
    {μ : SplitMeasure H} (hμ : IsSplitHaar μ) :
    (μ.map (logs C.charH)).IsAddHaarMeasure ∧ μ.map (logs C.charH) (box C.rank) = 1 := by
  let _ := hH.isAffineHom
  let _ := hH.smooth
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let _ := hμ.1
  let _ := hμ.2.1
  let _ : Nonempty (characterTorsion H) := ⟨0⟩
  let _ := free_torsion C.coords.source (characterTorsion H)
  have hm := (continuous_logs C.charH).measurable
  have hb : μ.map (logs C.charH) (box C.rank) = 1 := by
    rw [Measure.map_apply hm (box_measurable _), preimage_box, hμ.2.2.2 _ _ C.basisH,
      Nat.card_unique, Nat.cast_one, inv_one]
  have hsur := C.surjective_logs hs hH
  have hinv : (μ.map (logs C.charH)).IsAddLeftInvariant := by
    constructor
    intro v
    obtain ⟨z, rfl⟩ := hsur v
    rw [Measure.map_map (measurable_const_add _) hm]
    conv_rhs => rw [← map_mul_left_eq_self μ z, Measure.map_map hm (measurable_const_mul _)]
    congr 1
    funext x j
    exact (congrArg (dualEval F H (C.charH j)) (characterLog_mul F H z.val x.val)).symm
  exact ⟨{ lt_top_of_isCompact := fun _ hK =>
             measure_lt_top_of_isCompact_of_isAddLeftInvariant' (box_interior _) (by rw [hb]; simp) hK
           toIsOpenPosMeasure := (continuous_logs C.charH).isOpenPosMeasure_map hsur }, hb⟩

private theorem scalar_eq {c : ℝ≥0} {d : ℝ} {t : ℕ} (ht : 0 < t)
    (h : c • (t : ℝ≥0∞)⁻¹ = ENNReal.ofReal |d|) : (c : ℝ) = |d| * t := by
  change (c : ℝ≥0∞) * (t : ℝ≥0∞)⁻¹ = _ at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (abs_nonneg _), ← div_eq_mul_inv] at he
  exact (div_eq_iff (Nat.cast_pos.mpr ht).ne').mp he

/-- The ratio in the direction `μ = c • φ₊ν` counts the full cokernel
of character pullback. -/
theorem ratio_eq_index (hs : SplitCentreStatement.{u}) (hH : IsConnectedReductive H)
    {μ : SplitMeasure H} (hμ : IsSplitHaar μ) {ν : SplitMeasure I} (hν : IsSplitHaar ν)
    (hφ : Measurable φ) {c : ℝ≥0} (hc : μ = c • ν.map φ) :
    (c : ℝ) = (C.pull.range.index : ℝ) := by
  let _ := hν.2.1
  let _ : Nonempty (characterTorsion I) := ⟨0⟩
  let B := C.coords.onLogs C.pull
  let e := (B.equivOfDetNeZero (C.coords.det_onLogs_ne_zero C.pull C.injective)).toContinuousLinearEquiv
  have hm : MeasurableSet (B '' box C.rank) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image' (box_measurable _)
  have he (z : positiveCentre I) : logs C.charH (φ z) = B (logs C.charI z) := by
    have h := C.coords.onLogs_eval C.pull (characterLog F I z.val)
    funext j
    exact (C.evaluation z (C.charH j)).trans (congrFun h j).symm
  have hp : φ ⁻¹' (logs C.charH ⁻¹' (B '' box C.rank)) = logBox C.charI := by
    rw [← preimage_box]
    ext z
    change logs C.charH (φ z) ∈ B '' box C.rank ↔ logs C.charI z ∈ box C.rank
    rw [he]
    constructor
    · rintro ⟨x, hx, heq⟩
      rwa [← (show Function.Injective B from e.injective) heq]
    · exact Set.mem_image_of_mem _
  obtain ⟨hhaar, hbox⟩ := C.logs_haar hs hH hμ
  have h := Measure.addHaar_image_linearMap (μ.map (logs C.charH)) B (box C.rank)
  have hlog := (continuous_logs C.charH).measurable
  rw [hbox, mul_one, Measure.map_apply hlog hm, hc, Measure.smul_apply,
    Measure.map_apply hφ (hm.preimage hlog), hp, hν.2.2.2 _ _ C.basisI] at h
  rw [C.coords.index_eq C.pull (C.coords.freeMap_injective C.pull C.injective)]
  exact scalar_eq Nat.card_pos h

end ConormCharacters

namespace EllipticEndoscopy.Measures

variable {L : QuasiSplitChart F} {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : EllipticEndoscopy L} {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{u}}
    {hG : IsConnectedReductive G}

private theorem ratio_of_compatible (m : A.Measures D ha) (M : EllipticMeasures hG θ)
    (hs : SplitCentreStatement.{u}) {ν : SplitMeasure I} (hν : IsSplitHaar ν)
    (j : I ⟶ G) (hcomp : CompatibleSplitHaar θ j M.dz ν)
    (i : positiveCentre I → positiveTwistedCentre θ)
    (hinc : ∀ z, (i z).val = AdelicGroupPoints.map F I G j z.val)
    (C : ConormCharacters (m.n ∘ i)) : (m.ratio M : ℝ) = (C.pull.range.index : ℝ) := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ := A.M.reductive.isAffineHom
  let _ := A.M.reductive.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  have hm : Measurable m.n := m.n.continuous.measurable
  have hi : Measurable i := by
    apply Measurable.subtype_mk
    change Measurable (fun z => (i z).val)
    rw [funext hinc]
    exact ((AdelicGroupPoints.map F I G j).continuous.comp continuous_subtype_val).measurable
  have hsub : MeasurableEmbedding (fun z : positiveTwistedCentre θ => z.val) :=
    MeasurableEmbedding.subtype_coe (closed_twistedCentre hs hG θ).measurableSet
  have hmap : ν.map i = M.dz := by
    apply hsub.map_injective
    rw [Measure.map_map hsub.measurable hi]
    have he : (fun z : positiveTwistedCentre θ => z.val) ∘ i =
        fun z => AdelicGroupPoints.map F I G j z.val := funext hinc
    rw [he]
    exact hcomp
  apply C.ratio_eq_index hs A.M.reductive m.split hν (hm.comp hi)
  rw [← Measure.map_map hm hi, hmap]
  exact (m.ratio_spec M hs).2

/-- Use the positive centre of an elliptic stable centralizer to compute the
conorm scalar. The map `i` is the centralizer inclusion on positive points. -/
theorem ratio_eq_character_index (m : A.Measures D ha) (M : EllipticMeasures hG θ)
    (hs : SplitCentreStatement.{u}) (p : rationalPoints G) (hp : IsElliptic hG θ p)
    {ν : SplitMeasure (Centralizer.stable hG θ p)} (hν : IsSplitHaar ν)
    (i : positiveCentre (Centralizer.stable hG θ p) → positiveTwistedCentre θ)
    (hinc : ∀ z, (i z).val = AdelicGroupPoints.map F _ G (stableι hG θ p) z.val)
    (C : ConormCharacters (m.n ∘ i)) : (m.ratio M : ℝ) = (C.pull.range.index : ℝ) :=
  m.ratio_of_compatible M hs hν (stableι hG θ p) (M.split.2 p hp ν hν) i hinc C

end EllipticEndoscopy.Measures

end Langlands.Stabilization.TwistedElliptic

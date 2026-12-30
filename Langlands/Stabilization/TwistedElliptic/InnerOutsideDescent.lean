import Langlands.Stabilization.TwistedElliptic.InnerOutsideComparison
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof

/-! # Descent of the stabilizer away from a finite set -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity GeometricTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {B H I : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

namespace GeometricTransport

/-- The subgroup of geometric adelic points trivial on the given places. -/
def away (H : GroupScheme (Spec (CommRingCat.of F))) (s : Finset (Place F)) :
    Subgroup (WidePoints H) :=
  ⨅ p ∈ s, (Lie.affineMap H ((specialize p).restrictScalars F)).ker

theorem mem_away (s : Finset (Place F)) (w : WidePoints H) :
    w ∈ away H s ↔ ∀ p ∈ s, Lie.affineMap H ((specialize p).restrictScalars F) w = 1 := by
  simp only [away, Subgroup.mem_iInf, MonoidHom.mem_ker]

theorem conjugate_mem_away (e : overClosure B ≅ overClosure H) (x : WidePoints H)
    (s : Finset (Place F)) (w : WidePoints B) :
    conjugate e x w ∈ away H s ↔ w ∈ away B s := by
  rw [mem_away, mem_away]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  change Lie.affineMap H _ (x * transport e _ w * x⁻¹) = 1 ↔ _
  rw [map_mul, map_mul, map_inv, ← transport_natural, mul_inv_eq_one, mul_eq_left,
    map_eq_one_iff _ (MulEquiv.injective _)]

theorem specialize_extend (p : Place F) (g : AdelicGroupPoints F H) :
    Lie.affineMap H ((specialize p).restrictScalars F) (extend H g) =
      Lie.affineMap H (Algebra.TensorProduct.includeRight :
        placeCompletion F p →ₐ[F] K ⊗[F] (placeCompletion F p))
        (AdelicGroupPoints.atPlace F H p g) := by
  have h : ((specialize p).restrictScalars F).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight.comp (adeleProjection F p) := by
    ext t
    rfl
  rw [extend, ← Lie.affineMap_comp, h, Lie.affineMap_comp]
  rfl

theorem right_inj [IsAffine H.X.left] (p : Place F) :
    Function.Injective (Lie.affineMap H (Algebra.TensorProduct.includeRight :
      placeCompletion F p →ₐ[F] K ⊗[F] (placeCompletion F p))) := by
  intro x y h
  apply H.affinePointEvaluation_injective (placeCompletion F p)
  funext a
  apply Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective
  let j : placeCompletion F p →ₐ[F] K ⊗[F] (placeCompletion F p) :=
    Algebra.TensorProduct.includeRight
  have he := congrArg (fun z => H.affinePointEvaluation
    (CommAlgCat.of F (K ⊗[F] (placeCompletion F p))) z a) h
  change H.affinePointEvaluation _ (H.affinePointMap (CommAlgCat.ofHom j) x) a =
    H.affinePointEvaluation _ (H.affinePointMap (CommAlgCat.ofHom j) y) a at he
  rw [affinePointEvaluation_map, affinePointEvaluation_map] at he
  exact he

theorem mem_outside_iff [IsAffine H.X.left] (s : Finset (Place F))
    (S : Subgroup (AdelicGroupPoints F H)) (g : AdelicGroupPoints F H) :
    g ∈ outside S s ↔ g ∈ S ∧ extend H g ∈ away H s := by
  simp only [outside, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker,
    mem_away, specialize_extend, map_eq_one_iff _ (right_inj _)]
  rfl

theorem extend_map (i : I ⟶ H) (g : AdelicGroupPoints F I) :
    extend H (AdelicGroupPoints.map F I H i g) = wideMap i (extend I g) :=
  (Category.assoc _ g i.hom.hom).symm

theorem exists_adelicImage [IsAffine I.X.left] (i : I ⟶ H) (hi : IsClosedSubgroup i)
    {w : WidePoints H} (hw : w ∈ (wideMap i).range)
    (hfix : ∀ σ : Gal F, action H σ w = w) :
    ∃ g ∈ adelicImage i, extend H g = w := by
  obtain ⟨t, rfl⟩ := hw
  have : Mono i.hom.hom := hi.mono_overHom
  have ht (σ : Gal F) : action I σ t = t := by
    apply (cancel_mono i.hom.hom).mp
    change wideMap i (action I σ t) = wideMap i t
    rw [← action_wideMap, hfix]
  obtain ⟨g, hg⟩ := exists_extend_of_fixed t ht
  exact ⟨AdelicGroupPoints.map F I H i g, ⟨g,rfl⟩, (extend_map i g).trans (congrArg _ hg)⟩

end GeometricTransport

namespace Enlargement

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

/-- The discrepancy acts trivially by conjugation on geometric stabilizer points
supported outside `s`. -/
def CentralAway (P : Enlargement M R) (D : TwistedInnerForm θ L) (z : WidePoints P.H)
    (s : Finset (Place F)) : Prop :=
  ∀ (σ : Gal F) (w : WidePoints P.H), w ∈ (wideMap P.i).range →
    w ∈ GeometricTransport.away P.H s → Commute (P.discrepancy D z σ) w

namespace Inner

variable (Y : P.Inner D) (x : WidePoints P.H) (y : WidePoints P.I)

/-- In local coefficient coordinates an outside map acts by one conjugation
on all inputs. At an exceptional place both projections are trivial. -/
theorem OutsideMap.local_formula {Y : P.Inner D} {x : WidePoints P.H}
    {s : Finset (Place F)} {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (he : Y.OutsideMap x s e) (p : Place F) :
    let j : placeCompletion F p →ₐ[F] LocalCoefficients p := Algebra.TensorProduct.includeRight
    ∃ z : Lie.AffinePoints P.H (LocalCoefficients p), ∀ g : outside (Y.stabilizer x) s,
      Lie.affineMap P.H j (AdelicGroupPoints.atPlace F P.H p (e g).val) =
        z * transport Y.e _ (Lie.affineMap Y.B j (AdelicGroupPoints.atPlace F Y.B p g.val)) *
        z⁻¹ := by
  intro j
  by_cases hp : p ∈ s
  · refine ⟨1, fun g => ?_⟩
    have ht {A : GroupScheme (Spec (CommRingCat.of F))}
        {S : Subgroup (AdelicGroupPoints F A)} (t : outside S s) :
        AdelicGroupPoints.atPlace F A p t.val = 1 := by
      have ht := t.property
      simp only [outside, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker] at ht
      exact ht.2 p hp
    simp [ht g, ht (e g)]
  obtain ⟨u, hu⟩ := he p hp
  refine ⟨localMap P.i p u * specializePoint P.H p x, fun g => ?_⟩
  have h := hu g
  change Lie.affineMap P.H ((specialize p).restrictScalars F) (extend P.H (e g).val) =
    (localMap P.i p u * specializePoint P.H p x) *
      Lie.affineMap P.H ((specialize p).restrictScalars F)
        (transport Y.e (GeomAdeles F) (extend Y.B g.val)) *
      (localMap P.i p u * specializePoint P.H p x)⁻¹ at h
  rw [← transport_natural Y.e (specialize p), specialize_extend, specialize_extend] at h
  exact h

theorem conjugate_action (z : WidePoints P.H) (σ : Gal F) (w : WidePoints Y.B) :
    conjugate Y.e z (action Y.B σ w) = P.discrepancy D z σ *
      action P.H σ (conjugate Y.e z w) * (P.discrepancy D z σ)⁻¹ := by
  change z * Y.wide (action Y.B σ w) * z⁻¹ = P.discrepancy D z σ *
    action P.H σ (z * Y.wide w * z⁻¹) * (P.discrepancy D z σ)⁻¹
  rw [discrepancy, map_mul, map_mul, map_inv, action_wide]
  group

theorem fixed_iff_of_centralAway {s : Finset (Place F)} {z : WidePoints P.H}
    (hz : P.CentralAway D z s) (w : WidePoints Y.B)
    (hw : conjugate Y.e z w ∈ (wideMap P.i).range)
    (hs : conjugate Y.e z w ∈ GeometricTransport.away P.H s) (σ : Gal F) :
    action Y.B σ w = w ↔ action P.H σ (conjugate Y.e z w) = conjugate Y.e z w := by
  have hc : P.discrepancy D z σ * conjugate Y.e z w * (P.discrepancy D z σ)⁻¹ =
      conjugate Y.e z w := by
    rw [(hz σ _ hw hs).eq, mul_inv_cancel_right]
  rw [← (conjugate Y.e z).injective.eq_iff, Y.conjugate_action]
  exact (congrArg (fun t => P.discrepancy D z σ * action P.H σ (conjugate Y.e z w) *
    (P.discrepancy D z σ)⁻¹ = t) hc.symm).to_iff.trans (by rw [mul_left_inj, mul_right_inj])

theorem corrected_mem_range_iff (g : AdelicGroupPoints F Y.B) :
    conjugate Y.e (wideMap P.i y * x) (extend Y.B g) ∈ (wideMap P.i).range ↔
      g ∈ Y.stabilizer x := by
  let S := (wideMap P.i).range
  let a := wideMap P.i y
  let b := x * Y.wide (extend Y.B g) * x⁻¹
  have ha : a ∈ S := ⟨y,rfl⟩
  rw [Y.mem_stabilizer]
  change a * x * Y.wide (extend Y.B g) * (a * x)⁻¹ ∈ S ↔ b ∈ S
  have h : a * x * Y.wide (extend Y.B g) * (a * x)⁻¹ = a * b * a⁻¹ := by
    unfold b
    group
  rw [h, S.mul_mem_cancel_right (S.inv_mem ha), S.mul_mem_cancel_left ha]

/-- Centrality of the corrected discrepancy off `s` suffices for the outside
identification, with precisely the indicated correction. -/
theorem exists_outsideMap_of_centralAway {s : Finset (Place F)}
    (hz : P.CentralAway D (wideMap P.i y * x) s) : ∃ e, Y.OutsideMap x s e := by
  have := Y.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  let z := wideMap P.i y * x
  let f := conjugate Y.e z
  suffices h : ∃ e, Y.GlobalOutsideMap x s e by
    obtain ⟨e, he⟩ := h
    exact ⟨e, he.outsideMap⟩
  rw [Y.exists_outsideMap_iff]
  refine ⟨y, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨hg, hs⟩ := (mem_outside_iff s (Y.stabilizer x) g).mp hg
    have hr := (Y.corrected_mem_range_iff x y g).mpr hg
    have ha := (conjugate_mem_away Y.e z s _).mpr hs
    have hfix (σ : Gal F) : action P.H σ (f (extend Y.B g)) = f (extend Y.B g) :=
      (Y.fixed_iff_of_centralAway hz _ hr ha σ).mp (action_extend _ _ _)
    obtain ⟨t, ht, he⟩ := exists_adelicImage P.i P.closedI hr hfix
    exact ⟨t, (mem_outside_iff s _ t).mpr ⟨ht, he.symm ▸ ha⟩, he⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ht, hs⟩ := (mem_outside_iff s (adelicImage P.i) t).mp ht
    have hr : extend P.H t ∈ (wideMap P.i).range := by
      obtain ⟨u, rfl⟩ := ht
      exact ⟨_, (extend_map P.i u).symm⟩
    let w := f.symm (extend P.H t)
    have hw : conjugate Y.e z w = extend P.H t := f.apply_symm_apply _
    have hfix (σ : Gal F) : action Y.B σ w = w := by
      apply (Y.fixed_iff_of_centralAway hz w (hw.symm ▸ hr) (hw.symm ▸ hs) σ).mpr
      rw [hw, action_extend]
    obtain ⟨g, hg⟩ := exists_extend_of_fixed w hfix
    have he : conjugate Y.e z (extend Y.B g) = extend P.H t := (congrArg f hg).trans hw
    refine ⟨_, ⟨g, (mem_outside_iff s _ g).mpr ⟨?_, ?_⟩, rfl⟩, he⟩
    · exact (Y.corrected_mem_range_iff x y g).mp (he.symm ▸ hr)
    · exact (conjugate_mem_away Y.e z s _).mp (he.symm ▸ hs)

end Inner
end Enlargement
end Langlands.Stabilization.TwistedElliptic

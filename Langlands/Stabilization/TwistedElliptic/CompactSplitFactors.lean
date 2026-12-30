import Langlands.Stabilization.TwistedElliptic.SplitMeasureAmbient
import Langlands.TraceFormula.GeometricKernel.JordanReduction
import Langlands.Global.AdelicUniformTemperednessTorusFrame
import Langlands.Global.AdelicStandardParabolicIwasawa
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.ArthurSiegelNormMinimality
import Langlands.Global.ArthurSiegelCoveringProof
import Langlands.Global.AdelicGroupHaarMeasure

/-! Compactness modulo positive central factors in a standard Levi. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj Pointwise Classical

namespace Langlands.Stabilization.TwistedElliptic.CompactClasses

open GroupScheme Global Global.AdelicGroupPoints Global.PositiveRealTorus
  TraceFormula.TwistedParabolic TraceFormula.GeometricKernel GroupScheme.RealTorusSpace
  Global.ArthurTruncation Global.ArthurParabolicSpaces Global.AdelicSiegelFactors

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "Gₐ" => AdelicGroupPoints F G

/-- The positive centre in logarithmic coordinates, with the topology on both sides. -/
theorem exists_centre_equiv (hG : IsConnectedReductive G) :
    ∃ E : positiveCentre G ≃ₜ* Multiplicative (RealCharacterDual F G),
      ∀ z, E z = characterLogHom F G z.val := by
  let f := (characterLogHom F G).toMonoidHom.comp (positiveCentre G).subtype
  have hf : Function.Bijective f := (isLogChart_centreLog hG).bijective
  let e := MulEquiv.ofBijective f hf
  refine ⟨{ e with
    continuous_toFun := (characterLogHom F G).continuous.comp continuous_subtype_val
    continuous_invFun := ?_ }, fun _ => rfl⟩
  rw [(isLogChart_centreLog hG).isInducing.continuous_iff]
  refine continuous_pi fun χ => ?_
  apply ((continuous_dualEval F G χ).comp continuous_toAdd).congr
  intro x
  exact congrArg (fun t : Multiplicative (RealCharacterDual F G) => t.toAdd χ)
    (e.apply_symm_apply x).symm

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

theorem centre_commutes {z : Gₐ} (hz : z ∈ positiveCentre G) (x : Gₐ) : x * z = z * x := by
  obtain ⟨T, i, hi⟩ := exists_isSplitComponent G
  rw [positiveCentre_eq_imageSubgroup hi] at hz
  obtain ⟨t, _, rfl⟩ := hz
  exact (commute_of_mem_center (hi.1.2 _ t) x).eq.symm

theorem centre_map (θ : G ≅ G) {z : Gₐ} (hz : z ∈ positiveCentre G) :
    map F G G θ.hom z ∈ positiveCentre G := by
  obtain ⟨T, i, hi⟩ := exists_isSplitComponent G
  exact map_mem_positiveCentre hi θ hz

omit [LocallyOfFiniteType G.X.hom] in
/-- A norm-one factor remains in a compact set when its product with an arbitrary
positive central point is in a compact set. -/
theorem compact_remove (hG : IsConnectedReductive G) {C : Set Gₐ} (hC : IsCompact C) :
    ∃ B : Set Gₐ, IsCompact B ∧ ∀ x ∈ normOneSubgroup F G,
      ∀ z ∈ positiveCentre G, z * x ∈ C → x ∈ B := by
  obtain ⟨E, hE⟩ := exists_centre_equiv hG
  let Z : Set Gₐ := Subtype.val '' (E.symm '' (characterLogHom F G '' C))
  have hZ : IsCompact Z := ((hC.image (characterLogHom F G).continuous).image
    E.symm.continuous).image continuous_subtype_val
  refine ⟨Z⁻¹ * C, hZ.inv.mul hC, ?_⟩
  intro x hx z hz hzx
  have hx' : characterLogHom F G x = 1 := (characterLog_eq_zero_iff F G x).mpr hx
  have hz' : z ∈ Z := by
    refine ⟨⟨z, hz⟩, ⟨characterLogHom F G (z * x), ⟨_, hzx, rfl⟩, ?_⟩, rfl⟩
    rw [map_mul, hx', mul_one, ← hE ⟨z, hz⟩]
    exact E.symm_apply_apply _
  simpa only [inv_mul_cancel_left] using Set.mul_mem_mul (Set.inv_mem_inv.mpr hz') hzx

set_option maxHeartbeats 600000 in
/-- Rational points have zero logarithm. Discreteness therefore still gives
finiteness after allowing arbitrary positive central translations. -/
theorem finite_principal (hG : IsConnectedReductive G) {C : Set Gₐ} (hC : IsCompact C) :
    {p : rationalPoints G | ∃ z ∈ positiveCentre G, z * principal F G p ∈ C}.Finite := by
  obtain ⟨B, hB, h⟩ := compact_remove hG hC
  let Γ := rationalSubgroup F G
  have hf := (Subgroup.tendsto_coe_cofinite_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G))
    hB.compl_mem_cocompact
  rw [Filter.mem_map, Filter.mem_cofinite] at hf
  have hf' : (((↑) : Γ → Gₐ) ⁻¹' B).Finite := by simpa using hf
  let incl : rationalPoints G → Γ := fun p => ⟨principal F G p,
    mem_rationalSubgroup_iff_principal.mpr ⟨p, rfl⟩⟩
  have hincl : Function.Injective incl := fun _ _ hp =>
    principal_injective (F := F) (G := G) (congrArg (fun x : Γ => x.val) hp)
  apply (hf'.preimage hincl.injOn).subset
  rintro p ⟨z, hz, hp⟩
  exact h (principal F G p) (rationalSubgroup_le_normOneSubgroup F G (incl p).property) z hz hp

variable [IsAffineHom G.X.hom] (D : StandardParabolicFamily F G)
  (J : StandardIndex F G D.i D.ν)

local notation "Δ" => simpleRelativeRoots D.i D.ν

/-- On a box for the simple roots of the Levi, the positive torus is bounded
modulo the image of the positive centre of the Levi. -/
theorem compact_torus (lo : characterLattice D.T → ℝ) (L : ℝ) :
    ∃ B : Set Gₐ, IsCompact B ∧ ∀ a : intrinsicSubgroup F D.T,
      (∀ β ∈ J.val, characterLog F D.T.toGrp a.val β ∈ Set.Icc (lo β) L) →
      ∃ w ∈ positiveCentre (D.M J), ∃ t ∈ B,
        positiveTorusMap F D.i a = map F (D.M J) G (D.l J ≫ D.p J) w * t := by
  obtain ⟨fr⟩ := StandardParabolicFamily.TorusFrame.nonempty D
  obtain ⟨I, hI, ⟨e⟩⟩ := D.isSplitTorus_T
  let := Fintype.ofFinite I
  let logT := positiveLogEquiv F D.T I e
  let lift : (Δ → ℝ) → intrinsicSubgroup F D.T := fun v =>
    logT.symm (Multiplicative.ofAdd (fr.e.symm (v, 0)))
  have hcont : Continuous lift := logT.symm.continuous.comp (continuous_ofAdd.comp
    (fr.e.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hlift (v : Δ → ℝ) : fr.crd (lift v).val = (v, 0) := by
    have he : characterLog F D.T.toGrp (lift v).val = fr.e.symm (v, 0) :=
      congrArg Multiplicative.toAdd (logT.apply_symm_apply (Multiplicative.ofAdd (fr.e.symm (v, 0))))
    rw [StandardParabolicFamily.TorusFrame.crd, he, fr.e.apply_symm_apply]
  let R : Set (Δ → ℝ) := Set.univ.pi fun α =>
    Set.Icc (min (lo α.val / fr.step α) 0) (max (L / fr.step α) 0)
  have hR : IsCompact R := isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨positiveTorusMap F D.i '' (lift '' R),
    (hR.image hcont).image (positiveTorusMap F D.i).continuous, ?_⟩
  intro a ha
  let v : Δ → ℝ := fun α => if α.val ∈ J.val then (fr.crd a.val).1 α else 0
  have hv : v ∈ R := by
    intro α _
    dsimp only [v]
    split_ifs with hα
    · rw [StandardParabolicFamily.TorusFrame.crd, fr.root]
      exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right (ha _ hα).1 (fr.step_pos α).le),
        (div_le_div_of_nonneg_right (ha _ hα).2 (fr.step_pos α).le).trans (le_max_left _ _)⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  let b := a * (lift v)⁻¹
  have hb : b.val * (lift v).val = a.val := inv_mul_cancel_right _ _
  have hbJ : ∀ β ∈ J.val, Lie.characterValue β b.val = 1 := by
    intro β hβ
    let α : Δ := ⟨β, J.property hβ⟩
    apply fr.characterValue_eq_one b.property (β := α)
    have he := congrArg (fun c : (Δ → ℝ) × (Fin fr.r → ℝ) => c.1 α)
      (fr.crd_mul b.val (lift v).val)
    rw [hb, hlift] at he
    change (fr.crd a.val).1 α = (fr.crd b.val).1 α + v α at he
    rw [show v α = (fr.crd a.val).1 α from ite_eq_left hβ] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  obtain ⟨s, hs⟩ := D.exists_splitPoint J b.property hbJ
  refine ⟨map F _ _ (D.a J) s.val, ?_, positiveTorusMap F D.i (lift v),
    ⟨_, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
  · rw [positiveCentre_eq_imageSubgroup (D.isCompatible J).splitComponent]
    exact ⟨s.val, s.property, rfl⟩
  · have hfac : CommGroupScheme.groupHom (D.f J) ≫ D.i = D.a J ≫ D.l J ≫ D.p J :=
      (D.isCompatible J).factor_comp
    rw [positiveTorusMap_apply, positiveTorusMap_apply, ← map_comp_apply_of_hom, ← hfac,
      map_comp_apply_of_hom, hs, ← map_mul, hb]

end Langlands.Stabilization.TwistedElliptic.CompactClasses

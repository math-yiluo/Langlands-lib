import Langlands.Stabilization.TwistedElliptic.FiniteTransporterRestriction
import Langlands.Stabilization.TwistedElliptic.SpecialObstructionInputs
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.Stabilization.Elliptic.FirstObstructionProduct
import Langlands.GroupScheme.Torus.QuotientRationalSurjectivityProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Lifting the finite part of a torus quotient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TorusResolution

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- A morphism over the algebraic closure preserves triviality at a specified place. -/
theorem TorusResolution.atWide_trivial (f : overClosure G ⟶ overClosure H)
    {x : WidePoints G} (v : NumberField.InfinitePlace F) (hx : atInfinity G v x = 1) :
    atInfinity H v (atWide f x) = 1 := by
  let e := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)
  have h : Lie.affineMap (overClosure G) (infiniteProjection v) (e.symm x) = 1 := by
    apply (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G
      (AlgebraicClosure F ⊗[F] v.Completion)).injective
    rw [map_one, Lie.affineBaseChangeEquiv_naturality]
    unfold e
    rw [MulEquiv.apply_symm_apply]
    exact hx
  unfold atInfinity atWide
  rw [← Lie.affineBaseChangeEquiv_naturality]
  rw [Lie.affineMap_apply] at h
  rw [Lie.affineMap_apply, ← Category.assoc]
  unfold e at h
  rw [h, MonObj.one_comp, map_one]

namespace Enlargement

variable {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} (P : Enlargement M R)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A section over the algebraic closure of the enlarged torus quotient. -/
theorem exists_section_v :
    ∃ s : overClosure R.V.toGrp ⟶ overClosure P.T.toGrp,
      s ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map P.v = 𝟙 _ := by
  have hs : (SubgroupFunctor.range P.s).IsRepresentedBy P.s := ⟨P.closedS.mono_overHom, rfl⟩
  have hk : (SubgroupFunctor.range P.s).IsRepresentedBy (kernelι P.v) :=
    ⟨inferInstance, P.quotient.2.2.2⟩
  have hker : IsTorus (GroupScheme.kernel P.v) := IsTorus.of_iso (hk.isoOfIsRepresentedBy hs) P.torusS
  let b := toAlgebraicClosure F
  let D := GroupScheme.baseChange b
  let f := (CommGroupScheme.baseChange b).map (Additive.ofMul P.v : P.T ⟶ R.V)
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) P.T P.maxT.1
  have hV := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) R.V R.torusV
  have hq : Surjective (D.map P.v).hom.hom.left := by
    have : Surjective P.v.hom.hom.left := P.quotient.2.1
    exact MorphismProperty.of_isPullback (baseChange_map_isPullback b P.v).flip inferInstance
  let : Epi (CommGroupScheme.groupHom f) :=
    hT.isTorus.epi_of_surjective_hom hV.isTorus (D.map P.v) hq
  have hK : IsTorus (GroupScheme.kernel (D.map P.v)) :=
    IsTorus.of_iso (kernelBaseChangeIso b P.v).symm (hker.baseChange (K := AlgebraicClosure F))
  let : Smooth (GroupScheme.kernel (CommGroupScheme.groupHom f)).X.hom := hK.smooth
  let : ConnectedSpace (GroupScheme.kernel (CommGroupScheme.groupHom f)).X.left := hK.connectedSpace
  obtain ⟨s, he⟩ := hV.exists_section_of_surjective_cocharacter f
    (hT.cocharacter_surjective_of_smooth_connected_kernel hV f)
  exact ⟨CommGroupScheme.groupHom s, congrArg CommGroupScheme.groupHom he⟩

/-- The section need not descend to the ground field. Its value on geometric
adeles already gives a lift with the prescribed support. -/
theorem lift_finite_torus (x : WidePoints R.V.toGrp)
    (hx : ∀ v, atInfinity R.V.toGrp v x = 1) :
    ∃ t : WidePoints P.T.toGrp, wideMap P.v t = x ∧ ∀ v, atInfinity P.T.toGrp v t = 1 := by
  obtain ⟨s, hs⟩ := P.exists_section_v
  refine ⟨atWide s x, ?_, fun v => atWide_trivial s v (hx v)⟩
  rw [← atWide_baseChange, ← atWide_comp, hs, atWide_id]

open TransporterConcrete

/-- Lifting the degree-zero component leaves a discrepancy in the kernel of
the quotient. It comes from a unique locally constant stable torus cochain. -/
theorem finite_torus_correction (c : R.tori.adelic.cycles) (hc : R.TrivialAtInfinity c) :
    ∃ (a : WidePoints P.T.toGrp) (r : Gal F → WidePoints P.S.toGrp),
      wideMap P.v a = c.val.2.2 ∧ (∀ v, atInfinity P.T.toGrp v a = 1) ∧
      IsLocallyConstant r ∧ (∀ σ v, atInfinity P.S.toGrp v (r σ) = 1) ∧
      ∀ σ, wideMap P.s (r σ) =
        wideMap (R.r ≫ P.incl) (c.val.2.1 σ) * a * (action P.T.toGrp σ a)⁻¹ := by
  obtain ⟨a, hv, ha⟩ := P.lift_finite_torus c.val.2.2 (fun v => (hc v).2.2)
  let b : Gal F → WidePoints P.T.toGrp := fun σ =>
    wideMap (R.r ≫ P.incl) (c.val.2.1 σ) * a * (action P.T.toGrp σ a)⁻¹
  have hb (σ : Gal F) : b σ ∈ (SubgroupFunctor.range P.s).carrier (base F) := by
    rw [← P.quotient.2.2.2, mem_range_kernelι_iff]
    change wideMap P.v (b σ) = 1
    let z : WidePoints R.V.toGrp := c.val.2.2
    change wideMap P.v a = z at hv
    have hcycle : action R.V.toGrp σ z =
        wideMap (R.r ≫ R.v) (c.val.2.1 σ) * z := c.property.2.2.2.2 σ
    unfold b
    rw [map_mul, map_mul, map_inv, TransporterConcrete.wideMap_action, hv, hcycle,
      ← TransporterConcrete.wideMap_comp (R.r ≫ P.incl) P.v (c.val.2.1 σ),
      Category.assoc, P.v_spec, mul_inv_cancel]
  choose r hr using fun σ => SubgroupFunctor.mem_range.mp (hb σ)
  have h (σ : Gal F) : wideMap P.s (r σ) = b σ := hr σ
  refine ⟨a, r, hv, ha, ?_, ?_, h⟩
  · refine IsLocallyConstant.desc r (wideMap P.s) ?_
      (TransporterConcrete.wideMap_injective P.closedS)
    rw [show wideMap P.s ∘ r = b from funext h]
    have hw : IsLocallyConstant c.val.2.1 := c.property.2.1
    exact ((hw.comp (wideMap (R.r ≫ P.incl))).mul (IsLocallyConstant.const a)).mul
      (AdelicCoefficient.isLocallyConstant_points P.T P.maxT.1 a).inv
  · intro σ v
    have : Mono P.s.hom.hom := P.closedS.mono_overHom
    have hσ := Adelic.atInfinity_action_congr σ v
      (show atInfinity P.T.toGrp v a = atInfinity P.T.toGrp v 1 by rw [ha, map_one])
    rw [map_one, map_one] at hσ
    apply (cancel_mono P.s.hom.hom).mp
    rw [← atInfinity_wideMap, h, MonObj.one_comp]
    unfold b
    have hu : atInfinity P.T.toGrp v (wideMap (R.r ≫ P.incl) (c.val.2.1 σ)) = 1 := by
      exact (atInfinity_wideMap (R.r ≫ P.incl) v (c.val.2.1 σ)).trans
        ((congrArg (· ≫ (R.r ≫ P.incl).hom.hom) ((hc v).2.1 σ)).trans (MonObj.one_comp _))
    rw [map_mul, map_mul, map_inv, hu, ha, hσ, inv_one, one_mul, one_mul]

end Enlargement

end Langlands.Stabilization.TwistedElliptic

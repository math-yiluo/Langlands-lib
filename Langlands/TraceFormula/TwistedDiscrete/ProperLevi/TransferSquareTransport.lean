import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareStatement
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.Global.AdelicIntertwiningAutomorphyReduction
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical

/-! # Transport of regularity regions and rational intertwining measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y X' Y' : InducingParabolic D M}

local notation "Ad" => AdelicGroupPoints F G

variable {tauA : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}
variable (H : X.Transport Y tauA) (H' : X'.Transport Y' tauA)

/-- A sufficiently deep parameter for the original presentation is deep enough for
any prescribed threshold in the transported presentation. -/
theorem regular (R : ℝ) : ∃ R' : ℝ, ∀ s : ComplexCharacterParameter F Y.P,
    X.r.IsRegularParameter X.hA X.hT R' (parameterRestrict H.parabolic.hom s) →
      Y.r.IsRegularParameter Y.hA Y.hT R s := by
  let e := H.ambient
  let r := X.r.compAmbientIso e
  have : Mono (X.r.data.i ≫ e.hom).hom.hom.left := by
    let : IsIso e.hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).hom)
    change Mono (X.r.data.i.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  let : Mono r.data.i.hom.hom.left := by
    change Mono (X.r.data.i ≫ e.hom).hom.hom.left
    infer_instance
  let : Fintype (relativeWeylGroup r.data.i) :=
    @Fintype.ofFinite _ (D.hG.finite_relativeWeylGroup _ r.isCompatible.maximalSplit)
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left :=
    inferInstanceAs (Mono (CommGroupScheme.groupHom X.r.data.f).hom.hom.left)
  have hp : X.p ≫ e.hom = H.parabolic.hom ≫ Y.p := H.mapP
  have hP : SubgroupFunctor.range Y.p = SubgroupFunctor.range (X.p ≫ e.hom) := by
    rw [hp, SubgroupFunctor.range_iso_comp]
  have hM : SubgroupFunctor.range (Y.l ≫ Y.p) = SubgroupFunctor.range (X.l ≫ X.p ≫ e.hom) := by
    rw [hp, ← Category.assoc, H.mapM, Category.assoc, SubgroupFunctor.range_iso_comp]
  obtain ⟨R', h⟩ := rootPresentationRegularityComparison F G Y.P M X.P M Y.A X.A
    Y.p Y.l Y.a Y.r (X.p ≫ e.hom) X.l X.a r Y.hA Y.hT X.hA X.hT D.hG
    H.parabolic.hom hp.symm hP hM R
  refine ⟨R', fun s hs => h s ?_⟩
  exact (eisensteinRegularityAmbientTransport F G G X.P M X.A X.p X.l X.a X.r e
    X.hA X.hT R' _).mpr hs

include H in
theorem radical_mem (v : Ad) :
    tauA v ∈ parabolicUnipotentImage F Y.p Y.iU ↔ v ∈ parabolicUnipotentImage F X.p X.iU := by
  have he (u : AdelicGroupPoints F X.U) :
      tauA (map F X.U G (X.iU ≫ X.p) u) =
        map F Y.U G (Y.iU ≫ Y.p) (map F X.U Y.U H.radical.hom u) := by
    rw [← H.adelic, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom,
      Category.assoc, H.mapP, ← Category.assoc, H.mapU, Category.assoc]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨map F Y.U X.U H.radical.inv u, tauA.injective ?_⟩
    change tauA (map F X.U G (X.iU ≫ X.p) _) = _
    rw [he, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, Iso.inv_hom_id_assoc]
    exact hu
  · rintro ⟨u, rfl⟩
    exact ⟨map F X.U Y.U H.radical.hom u, (he u).symm⟩

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem unit_point : innerAdelicPoint F G 1 = 1 := by
  unfold innerAdelicPoint GroupScheme.constantPoint
  rw [MonObj.comp_one]

include H H' in
/-- A pointwise comparison of twisted inputs gives the same comparison of
integrals. The normalized Haar measure is transported with the full rational
radical, then the smaller rational intersection is transported separately. -/
theorem integral {v : Ad → ℂ} (hv : X.IsForm v)
    {k : ℕ} (u : Fin k → Ad → ℂ) (hu : ∀ i, Y.IsForm (u i))
    (s : ComplexCharacterParameter F X.P) (t : ComplexCharacterParameter F Y.P)
    (c : Fin k → ℂ) (x y : Ad) (z : ℂ)
    (h : ∀ r ∈ parabolicUnipotentImage F X'.p X'.iU,
      z * X.hK.parameterTwist v s (r * x) =
        ∑ i, c i * Y.hK.parameterTwist (u i) t (tauA r * y))
    (hi : ∀ i, Integrable (Y.hK.intertwiningIntegrand Y.iU (Y'.iU ≫ Y'.p) 1 (u i) t y)
      (intertwiningMeasure F Y.p Y.iU (Y'.iU ≫ Y'.p) (innerAdelicPoint F G 1))) :
    z * X.hK.intertwiningIntegral X.iU (X'.iU ≫ X'.p) 1 v s x =
      ∑ i, c i * Y.hK.intertwiningIntegral Y.iU (Y'.iU ≫ Y'.p) 1 (u i) t y := by
  let j := X'.iU ≫ X'.p
  let j' := Y'.iU ≫ Y'.p
  let V := SubgroupFunctor.range j
  let V' := SubgroupFunctor.range j'
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F G V : Set Ad) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (X'.iU ≫ X'.p)
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F G V' : Set Ad) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (Y'.iU ≫ Y'.p)
  have hV : V = V'.comap H'.ambient.hom := by
    apply SubgroupFunctor.range_eq_comap_of_iso_square H'.ambient H'.radical
    unfold j j'
    rw [Category.assoc, H'.mapP, ← Category.assoc, H'.mapU, Category.assoc]
  obtain ⟨a, ha, hr, hp⟩ :=
    AdelicSubgroupPoints.exists_adelicSubgroupIso_of_eq_comap F H'.ambient V' V hV
  have he (r : AdelicSubgroupPoints.adelicPoints F G V) : (a r : Ad) = tauA r :=
    (ha r).trans (H'.adelic r)
  let w := innerAdelicPoint F G 1
  let Γ := intertwiningRationalSubgroup F X.p X.iU j w
  let Λ := intertwiningRationalSubgroup F Y.p Y.iU j' w
  have hsub (r : AdelicSubgroupPoints.adelicPoints F G V) : a r ∈ Λ ↔ r ∈ Γ := by
    unfold Λ Γ
    rw [mem_intertwiningRationalSubgroup_iff, mem_intertwiningRationalSubgroup_iff, hr, he,
      show w = 1 from unit_point, inv_one, one_mul, one_mul, mul_one, mul_one, radical_mem H]
  let E := LeftCosetSpace.measurableEquivOfMulEquiv a Γ Λ hsub
  let : (AdelicSubgroupPoints.normalizedHaarMeasure F G V').IsMulLeftInvariant := by
    unfold AdelicSubgroupPoints.normalizedHaarMeasure
    infer_instance
  have hE : MeasurePreserving E (intertwiningMeasure F X.p X.iU j w)
      (intertwiningMeasure F Y.p Y.iU j' w) :=
    LeftCosetSpace.measurePreserving_discreteQuotientMeasure a Γ Λ hsub
      (isDiscrete_intertwiningRationalSubgroup F X.p X.iU j w)
      (isDiscrete_intertwiningRationalSubgroup F Y.p Y.iU j' w) _ _ hp
  let f := X.hK.intertwiningIntegrand X.iU j 1 v s x
  let b := fun i => Y.hK.intertwiningIntegrand Y.iU j' 1 (u i) t y
  have heq (q : LeftCosetSpace Γ) : z * f q = ∑ i, c i * b i (E q) := by
    induction q using Quotient.inductionOn with
    | _ r =>
      change z * f (LeftCosetSpace.mk Γ r) = ∑ i, c i * b i (LeftCosetSpace.mk Λ (a r))
      have hx : IsLeftInvariantUnder F G (parabolicUnipotentImage F X.p X.iU) v :=
        fun g hg => hv.1.1 g (Subgroup.mem_sup_left hg)
      have hy (i) : IsLeftInvariantUnder F G (parabolicUnipotentImage F Y.p Y.iU) (u i) :=
        fun g hg => (hu i).1.1 g (Subgroup.mem_sup_left hg)
      unfold f b Γ Λ w
      simp_rw [X.hK.intertwiningIntegrand_mk X.iU j 1 X.hUR.1.isUnipotent hx,
        fun i => Y.hK.intertwiningIntegrand_mk Y.iU j' 1 Y.hUR.1.isUnipotent (hy i),
        unit_point, inv_one, one_mul, he]
      exact h r r.2
  change z * (∫ q, f q ∂intertwiningMeasure F X.p X.iU j w) =
    ∑ i, c i * ∫ q, b i q ∂intertwiningMeasure F Y.p Y.iU j' w
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_mul (c i)),
    ← hE.integral_comp E.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall heq)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquare

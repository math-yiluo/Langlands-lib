import Langlands.Stabilization.TwistedElliptic.StableCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.GroupScheme.AffineHomImageHopfAdapter
import Langlands.AnthropicFLT.Theorems.Thm_HopfAlgebra_faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Proof of the stable centralizer statement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer QuotientIntegration

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- A surjective morphism locally of finite type lifts every point with values in an
algebraically closed field: the fibre is a nonempty scheme locally of finite type over
the field, and a closed point of it is rational. -/
theorem exists_lift_of_surjective {X Y : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
    (f : X ⟶ Y) [Surjective f] [LocallyOfFiniteType f] (y : Spec (CommRingCat.of K) ⟶ Y) :
    ∃ x : Spec (CommRingCat.of K) ⟶ X, x ≫ f = y := by
  have : LocallyOfFiniteType (pullback.fst y f) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have : JacobsonSpace ↥(pullback y f) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.fst y f)
  obtain ⟨c, -⟩ := (pullback.fst y f).surjective (IsLocalRing.closedPoint K)
  obtain ⟨c', -, hc'⟩ := nonempty_inter_closedPoints
    (⟨c, Set.mem_univ c⟩ : (Set.univ : Set ↥(pullback y f)).Nonempty)
    isClosed_univ.isLocallyClosed
  refine ⟨pointOfClosedPoint (pullback.fst y f) c' hc' ≫ pullback.snd y f, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
    Category.id_comp]

namespace Centralizer

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- A point of the central part lies in the centre of the ambient group. -/
theorem centralPart_mem_center (U : Over (Spec (CommRingCat.of F)))
    (z : U ⟶ (centralPart hG θ p).X) :
    z ≫ (centralPartι hG θ p).hom.hom ≫ (full hG θ p).hom.hom.hom ∈ (center G).carrier U := by
  rw [← Grp.comp_hom_hom, centralPartι, subgroupIntersection_condition]
  apply (ambientCenter hG).represents.2.le U
  exact SubgroupFunctor.mem_range.mpr ⟨z ≫ (subgroupIntersectionSnd (full hG θ p).hom
    (ambientCenter hG).hom).hom.hom, rfl⟩

/-- A central point is fixed by `θ` if and only if it is fixed by `Ad(p) ∘ θ`. -/
theorem mem_fixed_iff_of_mem_center {U : Over (Spec (CommRingCat.of F))} {x : U ⟶ G.X}
    (hx : x ∈ (center G).carrier U) :
    x ∈ (endomorphismFixedSubgroup θ.hom).carrier U ↔
      x ∈ (endomorphismFixedSubgroup (adjointAt θ p).hom).carrier U := by
  rw [mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  have hc := (commute_of_mem_center hx (G.constantPoint p U)).eq
  constructor
  · intro h
    rw [h, ← hc, mul_inv_cancel_right]
  · intro h
    rw [mul_inv_eq_iff_eq_mul, hc] at h
    exact mul_left_cancel h

variable [CharZero F]

/-- Evaluation of the multiplication map on a point of the product. -/
theorem comp_multiplication {U : Over (Spec (CommRingCat.of F))}
    (w : U ⟶ (centralPart hG θ p ⊗ identityComponent (full hG θ p).group).X) :
    w ≫ (multiplication hG θ p).hom.hom =
      (w ≫ fst _ _ ≫ (centralPartι hG θ p).hom.hom) *
        (w ≫ snd _ _ ≫ (identityComponentι (full hG θ p).group).hom.hom) := by
  rw [multiplication, commutingSubgroupMultiplicationHom_hom, subgroupMultiplication,
    MonObj.comp_mul]

/-- The multiplication map followed by the inclusion of `C` factors through the image. -/
theorem projection_stableι :
    AffineHomImage.projection (multiplication hG θ p) ≫ stableι hG θ p =
      multiplication hG θ p ≫ (full hG θ p).hom := by
  rw [stableι, AffineHomImage.projection_inclusion_assoc]

/-- Evaluation of the inclusion of the stable centralizer on the image of a point of the
product. -/
theorem comp_projection_stableι {U : Over (Spec (CommRingCat.of F))}
    (w : U ⟶ (centralPart hG θ p ⊗ identityComponent (full hG θ p).group).X) :
    w ≫ (AffineHomImage.projection (multiplication hG θ p)).hom.hom ≫
        (stableι hG θ p).hom.hom =
      (w ≫ fst _ _ ≫ (centralPartι hG θ p).hom.hom ≫ (full hG θ p).hom.hom.hom) *
        (w ≫ snd _ _ ≫ (identityComponentι (full hG θ p).group).hom.hom ≫
          (full hG θ p).hom.hom.hom) := by
  have h := congrArg (fun f => f.hom.hom) (projection_stableι hG θ p)
  simp only [Grp.comp_hom_hom] at h
  rw [h, ← Category.assoc, comp_multiplication, MonObj.mul_comp]
  simp only [Category.assoc]

/-- Every product of a central and a neutral point lies in the stable centralizer. -/
theorem range_multiplication_le :
    SubgroupFunctor.range (multiplication hG θ p ≫ (full hG θ p).hom) ≤
      SubgroupFunctor.range (stableι hG θ p) := by
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  refine SubgroupFunctor.mem_range.mpr
    ⟨y ≫ (AffineHomImage.projection (multiplication hG θ p)).hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, projection_stableι]

/-- The neutral component lies in the stable centralizer. -/
theorem neutral_le_stable :
    SubgroupFunctor.range (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom) ≤
      SubgroupFunctor.range (stableι hG θ p) := by
  intro T x hx
  obtain ⟨d, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  apply range_multiplication_le
  refine SubgroupFunctor.mem_range.mpr ⟨lift 1 d, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_multiplication, lift_fst_assoc, lift_snd_assoc,
    MonObj.one_comp, one_mul, Grp.comp_hom_hom, Category.assoc]

/-- The twisted centre lies in the stable centralizer. -/
theorem twistedCenter_le_stable :
    twistedCenter θ ≤ SubgroupFunctor.range (stableι hG θ p) := by
  intro T x hx
  obtain ⟨hz, hθ⟩ := hx
  have hfix := (mem_fixed_iff_of_mem_center θ p hz).mp hθ
  rw [← (full hG θ p).represents.2] at hfix
  rw [← (ambientCenter hG).represents.2] at hz
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hfix
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hz
  let hpb := subgroupIntersection_isPullback (full hG θ p).hom (ambientCenter hG).hom
  let v : T ⟶ (centralPart hG θ p).X := hpb.lift y w (hy.trans hw.symm)
  have hv : v ≫ (centralPartι hG θ p).hom.hom = y := hpb.lift_fst _ _ _
  apply range_multiplication_le
  refine SubgroupFunctor.mem_range.mpr ⟨lift v 1, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_multiplication, lift_fst_assoc, lift_snd_assoc,
    MonObj.one_comp, mul_one, hv, hy]

/-- The stable centralizer lies in the full centralizer. -/
theorem stable_le_full :
    SubgroupFunctor.range (stableι hG θ p) ≤
      endomorphismFixedSubgroup (adjointAt θ p).hom := by
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [← (full hG θ p).represents.2]
  exact SubgroupFunctor.mem_range.mpr
    ⟨y ≫ (AffineHomImage.inclusion (multiplication hG θ p)).hom.hom, by
      rw [Category.assoc, ← Grp.comp_hom_hom, stableι]⟩

/-- The projection onto the schematic image is surjective on underlying schemes. -/
theorem projection_surjective :
    Surjective (AffineHomImage.projection (multiplication hG θ p)).hom.hom.left :=
  (AffineHomImageHopfAdapter.flat_and_surjective
    (fun _ _ _ _ K hΔ hS =>
      HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem K hΔ hS)
    (AffineHomImage.projection (multiplication hG θ p))).2

/-- The projection onto the schematic image is locally of finite type. -/
theorem projection_locallyOfFiniteType :
    LocallyOfFiniteType (AffineHomImage.projection (multiplication hG θ p)).hom.hom.left := by
  have : LocallyOfFiniteType
      ((AffineHomImage.projection (multiplication hG θ p)).hom.hom.left ≫
        (AffineHomImage.image (multiplication hG θ p)).X.hom) := by
    rw [Over.w]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (AffineHomImage.image (multiplication hG θ p)).X.hom

/-- Points with values in an algebraically closed field lift through the projection. -/
theorem exists_projection_lift (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K]
    (y : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)) ⟶
      (stable hG θ p).X) :
    ∃ w : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)) ⟶
        (centralPart hG θ p ⊗ identityComponent (full hG θ p).group).X,
      w ≫ (AffineHomImage.projection (multiplication hG θ p)).hom.hom = y := by
  have := projection_surjective hG θ p
  have := projection_locallyOfFiniteType hG θ p
  obtain ⟨w₀, hw₀⟩ := exists_lift_of_surjective (K := K)
    (AffineHomImage.projection (multiplication hG θ p)).hom.hom.left y.left
  let w₁ : ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))).left ⟶
      (centralPart hG θ p ⊗ identityComponent (full hG θ p).group).X.left := w₀
  have hw₁ : w₁ ≫ (AffineHomImage.projection (multiplication hG θ p)).hom.hom.left = y.left :=
    hw₀
  refine ⟨Over.homMk w₁ ?_, Over.OverMorphism.ext hw₁⟩
  rw [← Over.w (AffineHomImage.projection (multiplication hG θ p)).hom.hom, reassoc_of% hw₁]
  exact Over.w y

end Centralizer

open Centralizer

/-- The stable centralizer is a closed subgroup containing the twisted centre and the
neutral centralizer, contained in the full centralizer, with geometric points the products
of these two subgroups, and of finite rational index in the full rational centralizer. -/
theorem stableCentralizer : StableCentralizerStatement.{u} := by
  intro F _ _ G hG θ p
  dsimp only
  obtain ⟨hr, -, ⟨e⟩⟩ := schemeCentralizer G θ p (full hG θ p).group (full hG θ p).hom
    (full hG θ p).represents
  have hneutral : neutralPoints (full hG θ p).hom ≤ stablePoints hG θ p := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := neutral_le_stable hG θ p (Over.mk (𝟙 _)) ⟨y, rfl⟩
    exact ⟨w, hw⟩
  have hcent : stablePoints hG θ p ≤ (rationalTwist θ).centralizer p := by
    rw [← hr]
    rintro _ ⟨y, rfl⟩
    refine ⟨y ≫ (AffineHomImage.inclusion (multiplication hG θ p)).hom.hom, ?_⟩
    change (y ≫ _) ≫ (full hG θ p).hom.hom.hom = y ≫ (stableι hG θ p).hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, stableι]
  refine ⟨?_, neutral_le_stable hG θ p, twistedCenter_le_stable hG θ p, stable_le_full hG θ p,
    ?_, hneutral, hcent, ?_⟩
  · have : IsClosedImmersion (full hG θ p).hom.hom.hom.left := (full hG θ p).closed
    change IsClosedImmersion
      (AffineHomImage.inclusion (multiplication hG θ p) ≫ (full hG θ p).hom).hom.hom.left
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  · intro K _ _ _ x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      obtain ⟨w, rfl⟩ := exists_projection_lift hG θ p K y
      have hz := centralPart_mem_center hG θ p _ (w ≫ fst _ _)
      rw [Category.assoc] at hz
      refine ⟨w ≫ fst _ _ ≫ (centralPartι hG θ p).hom.hom ≫ (full hG θ p).hom.hom.hom,
        ⟨hz, (mem_fixed_iff_of_mem_center θ p hz).mpr ?_⟩,
        w ≫ snd _ _ ≫ (identityComponentι (full hG θ p).group).hom.hom ≫
          (full hG θ p).hom.hom.hom, ?_, ?_⟩
      · exact (full hG θ p).represents.2.le _ (SubgroupFunctor.mem_range.mpr
          ⟨w ≫ fst _ _ ≫ (centralPartι hG θ p).hom.hom, by simp only [Category.assoc]⟩)
      · exact SubgroupFunctor.mem_range.mpr
          ⟨w ≫ snd _ _, by simp only [Grp.comp_hom_hom, Category.assoc]⟩
      · rw [Category.assoc, comp_projection_stableι]
    · rintro ⟨z, hz, d, hd, rfl⟩
      exact Subgroup.mul_mem _ (twistedCenter_le_stable hG θ p _ hz)
        (neutral_le_stable hG θ p _ hd)
  · have : Finite (LeftQuotient ((neutralPoints (full hG θ p).hom).subgroupOf
        ((rationalTwist θ).centralizer p))) := Finite.of_equiv _ e.symm
    have : Finite (LeftQuotient ((stablePoints hG θ p).subgroupOf
        ((rationalTwist θ).centralizer p))) := by
      refine Finite.of_surjective
        (α := LeftQuotient ((neutralPoints (full hG θ p).hom).subgroupOf
          ((rationalTwist θ).centralizer p))) (Quotient.map' id ?_) ?_
      · intro a b hab
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        exact Subgroup.mem_subgroupOf.mpr (hneutral (Subgroup.mem_subgroupOf.mp hab))
      · intro q
        induction q using Quotient.inductionOn with
        | h a => exact ⟨Quotient.mk _ a, rfl⟩
    have : Nonempty (LeftQuotient ((stablePoints hG θ p).subgroupOf
        ((rationalTwist θ).centralizer p))) := ⟨Quotient.mk _ 1⟩
    exact Nat.card_pos

end Langlands.Stabilization.TwistedElliptic

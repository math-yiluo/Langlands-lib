import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.ThreeToriKernelProof
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Mathlib.Data.Fintype.Card

/-! # Finite index of the class edge of a torus resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

namespace TorusResolution

/-- The lift between the simply connected covers is finite, since its composite
with the ambient covering map is finite. -/
theorem isFinite_lift : IsFinite R.lift.hom.hom.left := by
  have : IsFinite R.πI.hom.hom.left := R.coverI.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion R.dI.hom.hom.left := R.coverI.isDerivedSubgroup.1
  have : IsClosedImmersion (identityComponentι I).hom.hom.left :=
    IdentityComponent.isClosedSubgroup_identityComponentι I
  have : IsClosedImmersion i.hom.hom.left := R.closed
  have : IsFinite R.πG.hom.hom.left := R.coverG.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion R.dG.hom.hom.left := R.coverG.isDerivedSubgroup.1
  have : IsFinite (R.πG.hom.hom.left ≫ R.dG.hom.hom.left) := by infer_instance
  have hs : IsFinite (R.lift.hom.hom.left ≫ R.πG.hom.hom.left ≫ R.dG.hom.hom.left) := by
    change IsFinite (R.lift ≫ R.πG ≫ R.dG).hom.hom.left
    rw [R.square]
    change IsFinite (R.πI.hom.hom.left ≫ R.dI.hom.hom.left ≫
      (identityComponentι I).hom.hom.left ≫ i.hom.hom.left)
    infer_instance
  exact IsFinite.of_comp _ (R.πG.hom.hom.left ≫ R.dG.hom.hom.left)

/-- The first map in the resolution is finite, including when the stable
centralizer is disconnected. -/
theorem isFinite_f : IsFinite R.f.hom.hom.left := by
  have := R.isFinite_lift
  exact isFinite_torusRestriction R.maxSsc.2.1 R.maxTsc.2.1 R.lift
    (Additive.ofMul R.f) R.f_spec.symm

/-- The first differential is injective on cocharacters after extending the field. -/
theorem cocharacterMap_f_injective (K : Type u) [Field K] [Algebra F K] :
    Function.Injective (RealTorusSpace.cocharacterMapInt
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (Additive.ofMul R.f : R.Ssc ⟶ R.Tsc))) := by
  let B := CommGroupScheme.baseChange (algebraBaseMap F K)
  let e : R.Ssc ⟶ R.Tsc := Additive.ofMul R.f
  have : IsFinite (CommGroupScheme.groupHom (B.map e)).hom.hom.left := by
    exact MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap F K) R.f).flip R.isFinite_f
  exact cocharacterMapInt_injective_of_isFinite (B.map e)

end TorusResolution

namespace ClassEdgeIndex

open KernelLevel Global ClassFieldTheory.Global GroupScheme.TorusPointsTensorGalois groupCohomology

/-- Suppose each finite family in `P` has labels in a fixed finite set `Y` such
that the ratios of images with the same label belong to a fixed finite set `M`.
Choosing one base point per label bounds the image by the size of `Y × M`. -/
private theorem finite_image {X W : Type u} [CommGroup W] (φ : X → W)
    (P : X → Prop) {M : Set W} (hM : M.Finite) (Y : Type u) [Finite Y]
    (h : ∀ {J : Type u} [Finite J] (x : J → X), (∀ i, P (x i)) →
      ∃ q : J → Y, ∀ i j, q i = q j → φ (x i) / φ (x j) ∈ M) :
    (φ '' {x | P x}).Finite := by
  classical
  let := hM.fintype
  let := Fintype.ofFinite Y
  let J := ULift.{u} (Fin (Fintype.card (Y × M) + 1))
  by_contra hi
  let e := Set.Infinite.natEmbedding (φ '' {x | P x}) hi
  have he (i : J) : ∃ x, P x ∧ φ x = (e i.down.val).val := (e i.down.val).property
  choose x hx hφ using he
  obtain ⟨q, hq⟩ := h x hx
  let base := Function.invFun q
  have hb (i : J) : q i = q (base (q i)) :=
    (Function.invFun_eq (f := q) (b := q i) ⟨i, rfl⟩).symm
  let code : J → Y × M := fun i =>
    (q i, ⟨φ (x i) / φ (x (base (q i))), hq _ _ (hb i)⟩)
  apply Fintype.not_injective_of_card_lt code (by simp [J])
  intro i j hij
  have h₁ : q i = q j := congrArg Prod.fst hij
  have h₂ : φ (x i) / φ (x (base (q i))) = φ (x j) / φ (x (base (q j))) :=
    congrArg (fun a => a.2.val) hij
  rw [h₁, div_left_inj, hφ, hφ] at h₂
  exact ULift.ext (Fin.ext (e.injective (Subtype.ext h₂)))

variable [NumberField F] (D : ThreeTori F)

private abbrev residue : D.classes.cycles →* D.classes.H0 ⧸ D.classEdge.range :=
  (QuotientGroup.mk' D.classEdge.range).comp D.classes.classOf

private abbrev correct :=
  D.classes.toCycles (adelicCoefficient.1 D).2

private theorem residue_correct (u : LocallyConstant (Gal F) (Classes D.A)) (v : Classes D.B) :
    residue D (correct D (u, v)) = 1 := by
  have h : D.classes.classOf (correct D (u, v)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨(u, v), rfl⟩
  rw [residue, MonoidHom.comp_apply, h, map_one]

/-- The last term of the filtration consists of fixed classes. A fixed
geometric adelic representative descends to an adelic point. -/
private theorem fixed_image :
    (residue D '' {x : D.classes.cycles | x.val.1 = 1 ∧ x.val.2.1 = 1}).Finite := by
  let φ : fixedClasses D.C →* D.classes.H0 ⧸ D.classEdge.range :=
    (QuotientGroup.mk' D.classEdge.range).comp
      (D.classes.edge (fixedClasses D.C).subtype (fun σ x => x.property σ))
  have hf : Finite φ.range := by
    refine finite_fixed_image D.C D.torusC (H := D.classes.H0 ⧸ D.classEdge.range) φ ?_
    intro m p hp he
    have := SplittingAssembly.isAffine_of_isTorus _ D.torusC
    obtain ⟨y, hy⟩ := exists_extend_of_fixed (G := D.C.toGrp) p hp
    apply (QuotientGroup.eq_one_iff (D.classes.edge (fixedClasses D.C).subtype
      (fun σ x => x.property σ) m)).mpr
    refine ⟨y, ?_⟩
    change D.classes.classOf _ = D.classes.classOf _
    apply congrArg D.classes.classOf
    apply Subtype.ext
    exact Prod.ext (funext fun _ => map_one D.projection.a)
      (Prod.ext (funext fun _ => map_one D.projection.b) ((congrArg (proj D.C) hy).trans he))
  refine (Set.toFinite (φ.range : Set _)).subset ?_
  rintro _ ⟨x, ⟨hd, hw⟩, rfl⟩
  have hm : x.val.2.2 ∈ fixedClasses D.C := by
    intro σ
    have hc := x.property.2.2.2.2 σ
    rw [hw, Pi.one_apply, map_one, one_mul] at hc
    exact hc
  let m : fixedClasses D.C := ⟨_, hm⟩
  have hx : x.val = (1, 1, m.val) := Prod.ext hd (Prod.ext hw rfl)
  let z : D.classes.cycles := ⟨(1, 1, m.val), hx ▸ x.property⟩
  exact ⟨m, congrArg (residue D) (show z = x from Subtype.ext hx.symm)⟩

section Comparison

variable {D} {E : IntermediateField F (AlgebraicClosure F)} [NumberField E] [IsGalois F E]
  [FiniteDimensional F E] {hA : Split D.A E} {hB : Split D.B E}
  (a : cocycles₂ (relativeIdeleClassRepresentation F E))
  (ha : Tate.IsTateClass (relativeIdeleClassRepresentation F E) (H2π _ a))

include ha in
/-- With injective first differential the invariant cocharacter in the comparison
of two models is zero, leaving only a total boundary and the last coordinate. -/
private theorem compare (hf : Function.Injective (post D.f E).hom)
    {x y : D.classes.cycles} (p : Model D E hA hB x) (q : Model D E hA hB y)
    (m : p.Form a) (n : q.Form a) (he : coord E D m.x = coord E D n.x) :
    residue D x / residue D y ∈ residue D ''
      {z : D.classes.cycles | z.val.1 = 1 ∧ z.val.2.1 = 1} := by
  have := latticeRepresentation_free F E D.B hB
  have := NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E D.B hB
  obtain ⟨t, ht⟩ := coord_kernel E D hA hB (m.x - n.x) (by rw [map_sub, he, sub_self])
  obtain ⟨s, u, v, hz, hd, hw⟩ := KernelTensor.compare _ _ _ (post D.f E) a ha m n t ht
  have hs : s.val = 0 := hf (hz.trans (map_zero _).symm)
  let U : LocallyConstant (Gal F) D.classes.A :=
    ⟨fun σ => value E hA (u (res E σ)), (res_lc E).comp (fun g => value E hA (u g))⟩
  let V : D.classes.B := value E hB v
  refine ⟨x / y / correct D (U, V), ⟨div_eq_one.mpr ?_, div_eq_one.mpr ?_⟩, ?_⟩
  · funext ⟨σ, τ⟩
    change x.val.1 (σ, τ) / y.val.1 (σ, τ) =
      classAction D.A σ (value E hA (u (res E τ))) * value E hA (u (res E σ)) /
        value E hA (u (res E (σ * τ)))
    rw [← p.hd, ← q.hd, ← value_sub, hd, hs, TensorProduct.tmul_zero, zero_add,
      value_add, value_sub, value_act, map_mul (res E), div_mul_eq_mul_div]
  · funext σ
    change x.val.2.1 σ / y.val.2.1 σ =
      classMap D.f (value E hA (u (res E σ))) * classAction D.B σ (value E hB v) / value E hB v
    rw [← p.hw, ← q.hw, ← value_sub, hw, value_add, value_sub, value_act, mul_div_assoc]
    exact congrArg (fun t => t * (classAction D.B σ (value E hB v) / value E hB v))
      (value_push D.f E hA hB (u (res E σ)))
  · refine (map_div (residue D) _ _).trans ?_
    rw [residue_correct]
    exact (div_one _).trans (map_div (residue D) _ _)

end Comparison

theorem finiteIndex (hf : ∀ L : Level F, Function.Injective (post D.f L).hom) :
    D.classEdge.range.FiniteIndex := by
  classical
  have := finite_bound D
  have hfin : (residue D '' {_x : D.classes.cycles | True}).Finite := by
    refine finite_image (residue D) (fun _ => True) (fixed_image D) (Bound D) ?_
    intro J _ y _
    let := Fintype.ofFinite J
    obtain ⟨L, hA, hB, hL⟩ := common_level y
    have : NumberField L := NumberField.of_module_finite F L
    let p (i) := Classical.choice (hL i)
    obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (H2π (relativeIdeleClassRepresentation F L))).mp
      inferInstance (fundamentalClasses F L)
    have ht : Tate.IsTateClass (relativeIdeleClassRepresentation F L) (H2π _ a) := by
      rw [ha]
      exact fundamentalTate F L
    let m (i) := Classical.choice ((p i).exists_form a ht)
    let key (i : J) : Bound D := ⟨coord L.toIntermediateField D (m i).x,
      coord_torsion L.toIntermediateField D hB _ _ (m i).norm⟩
    exact ⟨key, fun i j hij => compare a ht (hf L) (p i) (p j) (m i) (m j)
      (congrArg Subtype.val hij)⟩
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Set.finite_univ_iff.mp
  refine hfin.subset ?_
  intro a _
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective D.classEdge.range a
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective D.classes.boundaries b
  exact ⟨c, trivial, rfl⟩

end ClassEdgeIndex

/-- The class edge of a torus resolution has finite index. -/
theorem TorusResolution.finiteIndex_classEdge [NumberField F] :
    R.tori.classEdge.range.FiniteIndex :=
  ClassEdgeIndex.finiteIndex R.tori (fun L => R.cocharacterMap_f_injective L)

end Langlands.Stabilization.TwistedElliptic

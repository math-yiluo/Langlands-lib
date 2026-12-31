import Langlands.Stabilization.TwistedElliptic.LevelTensor
import Langlands.Stabilization.TwistedElliptic.WeilAugmentation
import Langlands.Stabilization.TwistedElliptic.AmbientContinuity
import Langlands.Global.NumberFieldAdeleContinuousTensor
import Langlands.Global.AdelesLocallyCompactProof
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingReduction
import Langlands.GaloisCohomology.Local.FiniteLevelCoboundary
import Mathlib.LinearAlgebra.Countable

/-! # A norm criterion for continuity out of an adelic torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Topology TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic.NormTest

open GroupScheme ClassFieldTheory.Global GroupScheme.TorusPointsTensorGalois
open _root_.Langlands.Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction

section Topology

private theorem continuous_of_products {G H X Ix : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BaireSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace X] [SigmaCompactSpace X] [Countable Ix]
    (f : Ix → X → G) (hf : ∀ i, Continuous (f i)) (a : G →* H)
    (ha : ∀ i, Continuous (a ∘ f i)) (r : Set G) (hr : r.Countable)
    (h : ∀ g : G, ∃ (n : ℕ) (l : Fin n → Ix) (x : Fin n → X), g / ∏ i, f (l i) (x i) ∈ r) :
    Continuous a := by
  have : Countable r := hr.to_subtype
  let J := Σ n : ℕ, (Fin n → Ix) × r
  let b : (Σ j : J, Fin j.1 → X) → G := fun ⟨⟨_, l, c⟩, x⟩ => c.val * ∏ i, f (l i) (x i)
  have hb : Continuous b := by
    refine continuous_sigma fun ⟨n, l, c⟩ => ?_
    change Continuous fun x : Fin n → X => c.val * ∏ i, f (l i) (x i)
    exact continuous_const.mul (continuous_finsetProd (f := fun i (x : Fin n → X) =>
      f (l i) (x i)) Finset.univ fun i _ =>
      (hf (l i)).comp (continuous_apply i))
  have hs : Function.Surjective b := by
    intro g
    obtain ⟨n,l,x,hx⟩ := h g
    exact ⟨⟨⟨n,l,⟨_,hx⟩⟩,x⟩, div_mul_cancel _ _⟩
  refine continuous_of_comp_of_range_mem_nhds b hb (by rw [hs.range_eq]; exact Filter.univ_mem) a ?_
  refine continuous_sigma fun ⟨n, l, c⟩ => ?_
  change Continuous fun x : Fin n → X => a (c.val * ∏ i, f (l i) (x i))
  simp only [map_mul, map_prod]
  exact continuous_const.mul (continuous_finsetProd (f := fun i (x : Fin n → X) =>
    a (f (l i) (x i))) Finset.univ fun i _ =>
    (ha (l i)).comp (continuous_apply i))

private theorem countable_preimage {G H : Type*} [CommGroup G] [CommGroup H] (i : G →* H)
    (hk : (i.ker : Set G).Countable) {s : Set H} (hs : s.Countable) :
    (i ⁻¹' s).Countable := by
  have hf (y : H) : {x | i x = y}.Countable := by
    by_cases hy : ∃ x, i x = y
    · obtain ⟨x, rfl⟩ := hy
      refine (hk.image (fun z => z * x)).mono fun z hz => ?_
      exact ⟨z / x, MonoidHom.mem_ker.mpr (by rw [map_div, show i z = i x from hz, div_self']),
        div_mul_cancel z x⟩
    · exact Set.countable_empty.mono fun x hx => (hy ⟨x,hx⟩).elim
  exact (hs.biUnion fun y _ => hf y).mono fun x hx => Set.mem_iUnion₂.mpr ⟨i x, hx, rfl⟩

private theorem countable_tensor {R M N : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Countable M] [Countable N] : Countable (M ⊗[R] N) := by
  let f : List (M × N) → M ⊗[R] N := fun l => (l.map fun p => p.1 ⊗ₜ[R] p.2).sum
  suffices Function.Surjective f from this.countable
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact ⟨[(x,y)], by simp [f]⟩
  | add x y hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨l',rfl⟩ := hy
    exact ⟨l ++ l', by simp [f]⟩

end Topology

variable {F : Type u} [Field F] [NumberField F]
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The universal idèle as a unit with coefficients in continuous functions. -/
private def family : (E ⊗[F] C(Ideles E, Adeles F))ˣ :=
  let u : C(Ideles E, Adeles E)ˣ :=
    ⟨⟨fun a => a.val, Units.continuous_val⟩, ⟨fun a => (a⁻¹).val, Units.continuous_val.comp continuous_inv⟩,
      by ext a; exact a.val_inv, by ext a; exact a.inv_val⟩
  Units.map (adeleContinuousMapTensorAlgEquiv F E (Ideles E)).symm.toAlgHom.toMonoidHom u

private theorem family_eval (a : Ideles E) :
    Units.map (TensorGaloisPoint.tensorMap F E
      (ContinuousMap.evalAlgHom F (Adeles F) a)).toMonoidHom (family E) =
      Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom a := by
  apply Units.ext
  apply (numberFieldAdeleTensorEquiv F E).injective
  let d := adeleContinuousMapTensorAlgEquiv F E (Ideles E)
  change numberFieldAdeleTensorEquiv F E (Algebra.TensorProduct.lTensor E
    (ContinuousMap.evalAlgHom F (Adeles F) a) (family E).val) =
    numberFieldAdeleTensorEquiv F E ((numberFieldAdeleTensorEquiv F E).symm a.val)
  rw [AlgEquiv.apply_symm_apply]
  refine (DFunLike.congr_fun (eval_comp_adeleContinuousMapTensorAlgHom F E (Ideles E) a)
    (family E).val).symm.trans ?_
  exact congrArg (fun b : C(Ideles E, Adeles E) => b a)
    (d.apply_symm_apply ⟨fun b => b.val, Units.continuous_val⟩)

variable [FiniteDimensional F E] [IsGalois F E] [IsAffine T.X.left]
  (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))

/-- The idèle evaluated on an extension-field cocharacter and normed down to the base. -/
def normPoint : Ideles E →* Adelic.Points T (Adeles F) :=
  (WeilGm.transferPoint F E T (CommGroupScheme.groupHom ν) (Adeles F)).comp
    (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom)

theorem continuous_normPoint : Continuous (normPoint E ν) := by
  let : TopologicalSpace (CommAlgCat.of F (Adeles F)) := inferInstanceAs (TopologicalSpace (Adeles F))
  let z := WeilGm.transferPoint F E T (CommGroupScheme.groupHom ν)
    C(Ideles E, Adeles F) (family E)
  have he (a : Ideles E) : normPoint E ν a = GroupScheme.affinePointMap T.toGrp
      (CommAlgCat.ofHom (ContinuousMap.evalAlgHom F (Adeles F) a)) z := by
    unfold normPoint
    rw [MonoidHom.comp_apply, ← family_eval]
    exact WeilGm.transferPoint_naturality F E T (CommGroupScheme.groupHom ν) _ _
  apply (continuous_affinePoints_iff T.toGrp (CommAlgCat.of F (Adeles F)) _).mpr
  intro b
  refine (affinePointEvaluation T.toGrp (CommAlgCat.of F C(Ideles E, Adeles F)) z b).continuous.congr ?_
  intro a
  rw [he]
  exact (affinePointEvaluation_map T.toGrp
    (CommAlgCat.ofHom (ContinuousMap.evalAlgHom F (Adeles F) a)) z b).symm

omit [NumberField E] [FiniteDimensional F E] [IsGalois F E] [IsAffine T.X.left] in
/-- The class of a base adelic point, computed at a finite level. -/
theorem class_extend (x : Points T (Adeles F)) :
    levelClass T E (TensorGaloisPoint.extend F E (Adeles F) T.toGrp x) =
      proj T (extend T.toGrp x) := by
  rw [levelClass_apply, Elliptic.affineMap_levelMap_extend]
  rfl

variable (s : (E ≃ₐ[F] E) → Gal F)
  (hs : ∀ g, AlgEquiv.restrictNormalHom E (s g) = g)

include hs in
/-- On classes the adelic norm is the product computed with any lifts. -/
theorem normPoint_class (b : Ideles E) :
    proj T (extend T.toGrp (normPoint E ν b)) =
      ∏ g, classAction T (s g) (ideleValue T E ν b) := by
  let p := WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) (E ⊗[F] Adeles F)
    (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b)
  rw [← class_extend E]
  change levelClass T E (TensorGaloisPoint.extend F E (Adeles F) T.toGrp
    (TensorGaloisPoint.norm F E (Adeles F) T p)) =
    ∏ g, classAction T (s g) (levelClass T E p)
  rw [TensorGaloisPoint.extend_norm, map_prod]
  refine Finset.prod_congr (by ext; simp) fun g _ => ?_
  rw [classAction_levelClass, show (s g).restrictNormal E = g from hs g]

variable (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)

local notation "D" => latticeRepresentation F E T
local notation "M" => relativeIdeleClassRepresentation F E
local notation "V" => (M ⊗ D : Rep Tate.IntegralScalar (E ≃ₐ[F] E))
local notation "inclT" => (MonoidHom.comp (proj T) (extend (CommGroupScheme.toGrp T)))

omit [FiniteDimensional F E] [IsGalois F E] in
include ht in
private theorem countable_ker : ((inclT).ker : Set (Points T (Adeles F))).Countable := by
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Additive Eˣ) := Function.Injective.countable
    (f := fun u : Additive Eˣ => (u.toMul : E)) (fun _ _ e => Additive.toMul.injective (Units.ext e))
  have : Module.Finite (ULift.{u} ℤ) D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T ht
  have : Countable D := Finsupp.Countable.of_moduleFinite (R := ULift.{u} ℤ)
  have hcount : Countable (Additive Eˣ ⊗[ULift.{u} ℤ] D) := countable_tensor
  have : Countable (Additive Eˣ ⊗[ULift.{u} ℤ] cocharacterLattice (baseChanged F E T)) := hcount
  have : Countable (Points T E) := Function.Injective.countable
    ((Coordinates.evalEquiv F E T E ht).symm.injective.comp Additive.ofMul.injective)
  let d := Lie.affineMap T.toGrp (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] Adeles F)
  refine ((Set.countable_range d).preimage
    (TensorGaloisPoint.extend_injective F E (Adeles F) T.toGrp)).mono fun x hx => ?_
  apply (levelClass_eq_one_iff T E _).mp
  rw [class_extend]
  exact hx

include hs in
private theorem norm_product (v : V) :
    ∃ (n : ℕ) (l : Fin n → D) (b : Fin n → Ideles E),
      inclT (∏ i, normPoint E (T := T) (l i) (b i)) =
        (tensorValue T E ht (∑ g, (V).ρ g v)).toMul := by
  induction v using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨b, rfl⟩ : ∃ b : Ideles E, (Additive.ofMul (QuotientGroup.mk b :
        IdeleClassGroup (𝓞 E) E) : M) = c := by
      obtain ⟨b,hb⟩ := QuotientGroup.mk_surjective (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) c)
      exact ⟨b, by rw [hb]; rfl⟩
    refine ⟨1, fun _ => x, fun _ => b, ?_⟩
    rw [Fin.prod_univ_one, MonoidHom.comp_apply, normPoint_class E (T := T) x s hs,
      map_sum, toMul_sum]
    refine Finset.prod_congr rfl fun g _ => ?_
    have hg : ∀ a : E, s g (algebraMap E (AlgebraicClosure F) a) =
        algebraMap E (AlgebraicClosure F) (g a) := by
      intro a
      exact (AlgEquiv.restrictNormal_commutes (s g) E a).symm.trans
        (congrArg (fun k : E ≃ₐ[F] E => algebraMap E (AlgebraicClosure F) (k a)) (hs g))
    rw [tensorValue_rho T E ht g (s g) hg, tensorValue_tmul T E ht b x, toMul_ofMul, toMul_ofMul]
  | add v w hv hw =>
    obtain ⟨n,l,b,hb⟩ := hv
    obtain ⟨m,l',b',hb'⟩ := hw
    refine ⟨n+m, Fin.append l l', Fin.append b b', ?_⟩
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, map_mul, hb, hb',
      map_add, Finset.sum_add_distrib, toMul_add]

omit [FiniteDimensional F E] in
private theorem invariant_lift (x : Points T (Adeles F)) :
    ∃ v : V, tensorValue T E ht v = Additive.ofMul (inclT x) ∧ ∀ g, (V).ρ g v = v := by
  obtain ⟨v,hv⟩ := levelClass_mem_range_tensorValue T E ht
    (TensorGaloisPoint.extend F E (Adeles F) T.toGrp x)
  rw [class_extend] at hv
  refine ⟨v, hv, fun g => ?_⟩
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g
  apply tensorValue_injective T E ht
  refine (tensorValue_rho T E ht _ σ (fun a => (AlgEquiv.restrictNormal_commutes σ E a).symm) v).trans ?_
  rw [hv, toMul_ofMul]
  exact congrArg (fun z => Additive.ofMul (proj T z)) (action_extend T.toGrp σ x)

/-- To test continuity of a homomorphism from an adelic torus, it suffices to use
all the cocharacter norms at a single finite Galois splitting level. -/
theorem continuous_of_norms {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hT : IsTorus T.toGrp) (a : Points T (Adeles F) →* H)
    (ha : ∀ x : D, Continuous (a ∘ normPoint E (T := T) x))
    (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp) :
    Continuous a := by
  classical
  have : IsTopologicalGroup (Points T (Adeles F)) := isTopologicalGroup_points hT
  have : LocallyCompactSpace (Points T (Adeles F)) := locallyCompactSpace_points hT
  have : T2Space (Points T (Adeles F)) := inferInstanceAs (T2Space (AdelicGroupPoints F T.toGrp))
  have : T2Space (Adeles E) := adeles_t2Space E
  have : SecondCountableTopology (Adeles E) := adeles_secondCountableTopology E
  have : LocallyCompactSpace (Adeles E) := adeles_locallyCompactSpace E
  have : LocallyCompactSpace (Ideles E) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : SecondCountableTopology (Adeles E)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (Ideles E) := Units.isEmbedding_embedProduct.secondCountableTopology
  have : Module.Free (ULift.{u} ℤ) D := latticeRepresentation_free F E T h
  have : Module.Finite (ULift.{u} ℤ) D :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T h
  have : Countable D := Finsupp.Countable.of_moduleFinite (R := ULift.{u} ℤ)
  obtain ⟨c,hc⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := E)
    (fundamentalClasses F E)
  have htate : Tate.IsTateClass M (groupCohomology.H2π M c.toCocycle₂) := by
    have hh := fundamentalTate F E
    rw [← hc] at hh
    exact hh
  let r : ((E ≃ₐ[F] E) → D) → Classes T := fun y =>
    (tensorValue T E h (∑ g, TorusClass.barTensor M D c.toCocycle₂ 0 g (y g))).toMul⁻¹
  refine continuous_of_products (fun x : D => ⇑(normPoint E (T := T) x))
    (fun x => continuous_normPoint E (T := T) x) a ha (inclT ⁻¹' Set.range r)
    (countable_preimage inclT (countable_ker E (T := T) h) (Set.countable_range r)) ?_
  intro p
  obtain ⟨v,hv,hfix⟩ := invariant_lift E (T := T) h p
  obtain ⟨w,y,-,hw⟩ := TorusClass.Augmentation.invariant_transfer (N := D) c.toCocycle₂ htate v hfix
  obtain ⟨n,l,b,hb⟩ := norm_product E (T := T) (GaloisCohomology.Local.restrictSection E)
    (GaloisCohomology.Local.restrictNormalHom_restrictSection E) h w
  refine ⟨n,l,b,y,?_⟩
  have hp : inclT p = (tensorValue T E h v).toMul := congrArg Additive.toMul hv.symm
  rw [map_div, hb, hp, hw, map_sub, toMul_sub]
  unfold r
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_inv]
  abel

end Langlands.Stabilization.TwistedElliptic.Adelic.NormTest

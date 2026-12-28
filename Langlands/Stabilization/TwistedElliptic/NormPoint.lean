import Langlands.Stabilization.TwistedElliptic.KernelNorm
import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacterTopology
import Langlands.Global.NumberFieldAdeleContinuousTensor
import Langlands.GroupScheme.Torus.WeilCocharacterTransfer

/-! # Adelic representatives of norm bars -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative Topology
open scoped CategoryTheory.MonObj TensorProduct NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open ClassFieldTheory.Global TorusDual WeilChain WeilTower
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype

variable {F : Type} [Field F] [NumberField F] (E : Level F)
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

variable [IsAffine T.X.left]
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

omit [IsAffine T.X.left] in
private theorem up_extend (z : Adelic.Points T (Adeles F)) :
    up F E T (TensorGaloisPoint.extend F E (Adeles F) T.toGrp z) = Adelic.extend T.toGrp z := by
  rw [up, TensorGaloisPoint.extend, ← Lie.affineMap_comp, upRing,
    Algebra.TensorProduct.map_comp_includeRight]
  rfl

variable (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E)

theorem normValue_adelic (x : Lattice T) (a : Ideles E) :
    normValue E ht c x (QuotientGroup.mk a) =
      Adelic.proj T (Adelic.extend T.toGrp (normPoint E (finiteLattice E ht x).toAdd a)) := by
  obtain ⟨s,hs⟩ := (show Function.Surjective (resE F E) from
    AlgEquiv.restrictNormalHom_surjective (AC F)).hasRightInverse
  let z := WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom (finiteLattice E ht x).toAdd)
    (E ⊗[F] Adeles F) (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom a)
  rw [normValue_mk E ht c x a s hs, ← up_extend E]
  change _ = Adelic.proj T (up F E T (TensorGaloisPoint.extend F E (Adeles F) T.toGrp
    (TensorGaloisPoint.norm F E (Adeles F) T z)))
  rw [TensorGaloisPoint.extend_norm, map_prod, map_prod]
  refine Finset.prod_congr (by ext; simp) fun g _ => ?_
  change Adelic.proj T (conj F (AC F) T (s g) (up F E T z)) = _
  rw [conj_up, show res F E (s g) = g from hs g]

variable {c₀ : FundamentalClass.ClassFamily.{0}} {hc₀ : FundamentalClass.Restriction c₀}
  (S : WeilMapSystem c₀ F (AlgebraicClosure F) hc₀)
  {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

local notation "f₀" => T₀.R.r ≫ T₀.R.v
local notation "p" => S.toGalois.toMonoidHom
local notation "cE" => ClassExtension.representative (c₀ F E)
local notation "q" => ContinuousMonoidHom.toMonoidHom (S.toLevel E)
local notation "tr₀" => transfer E cE p q (level_compatible E S) T₀ h hr hv

local instance affineV : IsAffine T₀.R.V.X.left :=
  SplittingAssembly.isAffine_of_isTorus _ T₀.R.torusV

theorem normEdge_mk (x : Lattice T₀.R.V) (a : Ideles E) :
    normEdge E c T₀ hv x (QuotientGroup.mk a) =
      T₀.R.tori.classEdge (normPoint E (finiteLattice E hv x).toAdd a) := by
  apply congrArg T₀.R.tori.classes.classOf
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl (normValue_adelic E hv c x a))

theorem continuous_normEdge (x : Lattice T₀.R.V) : Continuous (normEdge E c T₀ hv x) := by
  apply (QuotientGroup.isQuotientMap_mk (principalIdeles E)).continuous_iff.mpr
  exact (T₀.R.tori.continuous_classEdge.comp
    (continuous_normPoint E (finiteLattice E hv x).toAdd)).congr
      (fun a => (normEdge_mk E c T₀ hv x a).symm)

theorem regularBars_of_continuous (χ : T₀.R.ClassH0 →* ℂˣ) (hχ : Continuous χ) :
    RegularBars p f₀ (χ.comp tr₀) :=
  (regularBars_iff_norm E S T₀ h hr hv χ).mpr fun x =>
    hχ.comp (continuous_normEdge E cE T₀ hv x)

end Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel

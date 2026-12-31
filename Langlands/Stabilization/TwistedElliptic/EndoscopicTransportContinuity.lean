import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.Stabilization.TwistedElliptic.TransportNorm
import Langlands.Stabilization.TwistedElliptic.TorusNormTest
import Langlands.Stabilization.TwistedElliptic.WideCocharacterValue
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2

/-! # Continuity of the induced transport of pre-endoscopic classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 TorusResolution Adelic EndoscopicTorus
open Adelic.NormTest GaloisCohomology.Local
open _root_.Langlands.Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {I J : PreIndex L} {w : I.TorusMap J} {A : I.Lift J w}
  {B : A.Correction} {φ : (preClasses I.P).Transport (preClasses J.P)}

private theorem action_level_eq (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (E : IntermediateField F (AlgebraicClosure F)) [Normal F E]
    (p : Points T (E ⊗[F] Adeles F)) {τ τ' : Gal F}
    (hτ : AlgEquiv.restrictNormalHom E τ = AlgEquiv.restrictNormalHom E τ') :
    action T.toGrp τ (Lie.affineMap T.toGrp (Elliptic.levelMap E) p) =
      action T.toGrp τ' (Lie.affineMap T.toGrp (Elliptic.levelMap E) p) := by
  have he : τ.restrictNormal E = τ'.restrictNormal E := hτ
  have h (σ : Gal F) : action T.toGrp σ (Lie.affineMap T.toGrp (Elliptic.levelMap E) p) =
      Lie.affineMap T.toGrp (Elliptic.levelMap E)
        (TensorGaloisPoint.conjugate F E (Adeles F) T.toGrp (σ.restrictNormal E) p) :=
    (Elliptic.affineMap_levelMap_conjugate T.toGrp E σ p).symm
  rw [h, h, he]

private theorem continuous_on_norms (hφ : A.Induces B φ)
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E]
    [FiniteDimensional F E] [IsGalois F E]
    [IsAffine I.T.R.V.X.left] [IsAffine J.T.R.V.X.left]
    (hB : ∀ σ τ τ' : Gal F, AlgEquiv.restrictNormalHom E τ = AlgEquiv.restrictNormalHom E τ' →
      B.W σ τ = B.W σ τ' ∧ B.V τ = B.V τ')
    (hJ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj J.T.R.V).toGrp)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj I.T.R.V)) :
    Continuous ((φ.onH0.comp (preEdge I.P)) ∘ normPoint E (T := I.T.R.V) ν) := by
  obtain ⟨ξ, hξ⟩ := exists_atWide_cocharacterValue E (T := I.T.R.V) (U := J.T.R.V) A.c.hom hJ ν
  have hj : Continuous (preEdge J.P) := GroupTopology.coinduced_continuous _
  refine (hj.comp (continuous_normPoint E (T := J.T.R.V) ξ)).congr fun b => Eq.symm ?_
  let a := Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b
  let p := WeilGm.cocharacterValue F E I.T.R.V (CommGroupScheme.groupHom ν) (E ⊗[F] Adeles F) a
  let z := Lie.affineMap I.T.R.V.toGrp (Elliptic.levelMap E) p
  have hc : φ.c (proj I.T.R.V z) = ideleValue J.T.R.V E ξ b :=
    (hφ.2.2.1 z).trans (congrArg (proj J.T.R.V) (hξ a))
  let q : Gal F →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  have ha {τ τ' : Gal F} (he : q τ = q τ') :
      action I.T.R.V.toGrp τ z = action I.T.R.V.toGrp τ' z :=
    action_level_eq I.T.R.V E p he
  change φ.onH0 (preEdge I.P (normPoint E (T := I.T.R.V) ν b)) =
    preEdge J.P (normPoint E (T := J.T.R.V) ξ b)
  rw [preEdge_eq, preEdge_eq]
  refine φ.onH0_norm q (restrictSection E) (restrictNormalHom_restrictSection E)
    ((proj I.T.R.V).comp (extend I.T.R.V.toGrp))
    (fun σ x => congrArg (proj I.T.R.V) (action_extend I.T.R.V.toGrp σ x))
    ((proj J.T.R.V).comp (extend J.T.R.V.toGrp))
    (fun σ x => congrArg (proj J.T.R.V) (action_extend J.T.R.V.toGrp σ x))
    (proj I.T.R.V z) ?_ ?_ _ _ ?_ ?_
  · intro τ τ' he
    rw [hφ.2.2.2.2.1 τ z, hφ.2.2.2.2.1 τ' z, (hB 1 τ τ' he).2, ha he]
  · intro σ τ τ' he
    have he' : q (σ * τ) = q (σ * τ') := by rw [map_mul, map_mul, he]
    rw [hφ.2.2.2.2.2 σ τ z, hφ.2.2.2.2.2 σ τ' z, (hB σ τ τ' he).1, ha he']
  · exact normPoint_class E (T := I.T.R.V) ν (restrictSection E)
      (restrictNormalHom_restrictSection E) b
  · rw [hc]
    exact normPoint_class E (T := J.T.R.V) ξ (restrictSection E)
      (restrictNormalHom_restrictSection E) b

/-- A transport induced by a geometric lift and its locally constant corrections
is continuous in the edge topologies. -/
theorem endoscopicTransportContinuity : ContinuityStatement.{u} := by
  intro F _ _ L I J _ _ w _ A B φ hφ
  obtain ⟨K, hK⟩ := Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂
    F (AlgebraicClosure F) (B.lcW.prodMk (B.lcV.comp_continuous continuous_snd))
  obtain ⟨K₁, h₁⟩ := exists_finiteGalois_isSplitTorus I.T.R.V I.T.R.torusV
  obtain ⟨K₂, h₂⟩ := exists_finiteGalois_isSplitTorus J.T.R.V J.T.R.torusV
  let M := K ⊔ (K₁ ⊔ K₂)
  let E := M.toIntermediateField
  have hle : K.toIntermediateField ≤ E := show K ≤ M from le_sup_left
  have : NumberField E := NumberField.of_module_finite F E
  have : IsAffine I.T.R.V.X.left := SplittingAssembly.isAffine_of_isTorus _ I.T.R.torusV
  have : IsAffine J.T.R.V.X.left := SplittingAssembly.isAffine_of_isTorus _ J.T.R.torusV
  refine continuous_of_coinduced (preEdge I.P) φ.onH0 ?_
  refine continuous_of_norms E (T := I.T.R.V) I.T.R.torusV (φ.onH0.comp (preEdge I.P))
    (continuous_on_norms hφ E ?_ (h₂ M (le_trans le_sup_right le_sup_right)))
    (h₁ M (le_trans le_sup_left le_sup_right))
  intro σ τ τ' he
  have h := eq_of_restrictNormal_eq
    (c := fun p : Gal F × Gal F => (B.W p.1 p.2, B.V p.2)) hK E (IntermediateField.fixingSubgroup_le hle)
    (σ := σ) (σ' := σ) rfl he
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Langlands.Stabilization.TwistedElliptic

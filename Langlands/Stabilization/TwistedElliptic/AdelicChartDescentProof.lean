import Langlands.Stabilization.TwistedElliptic.SpecialSpaceInputs
import Langlands.Stabilization.TwistedElliptic.CriterionRational
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Galois descent for the adelic chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

/-- A Galois invariant geometric adele comes from an adele. -/
theorem exists_adele_of_fixed (x : GeomAdeles F) (hx : ∀ σ : Gal F, sigma σ x = x) :
    ∃ a : 𝔸[F], (1 : AlgebraicClosure F) ⊗ₜ[F] a = x := by
  classical
  let b := Module.Free.chooseBasis F 𝔸[F]
  let e := b.baseChange (AlgebraicClosure F)
  have hc (σ : Gal F) (y : GeomAdeles F) (i : Module.Free.ChooseBasisIndex F 𝔸[F]) :
      e.repr (sigma σ y) i = σ (e.repr y i) := by
    induction y using TensorProduct.inductionOn with
    | tmul a v =>
      change e.repr (σ a ⊗ₜ[F] v) i = σ (e.repr (a ⊗ₜ[F] v) i)
      simp only [e, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul,
        AlgEquiv.commutes]
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  have hfix (i : Module.Free.ChooseBasisIndex F 𝔸[F]) :
      e.repr x i ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) :=
    (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ => by rw [← hc, hx]
  choose d hd using fun i => IntermediateField.mem_bot.mp (hfix i)
  refine ⟨∑ i ∈ (e.repr x).support, d i • b i, ?_⟩
  rw [TensorProduct.tmul_sum]
  have hs := e.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hs
  refine Eq.trans ?_ hs
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hd i, IsScalarTower.algebraMap_smul]
  simp [e, TensorProduct.tmul_smul]

/-- Descent of a fixed point by descent of its affine coordinates. -/
theorem exists_extend_of_fixed [IsAffine G.X.left] (x : WidePoints G)
    (hx : ∀ σ : Gal F, action G σ x = x) : ∃ y : Lie.AffinePoints G 𝔸[F], extend G y = x := by
  refine CocharacterDatum.exists_affineMap_eq (G := G)
    (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F)
    (Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective)
    x (fun c => ?_)
  refine exists_adele_of_fixed ((CocharacterDatum.coord x).hom c) (fun σ => ?_)
  have hc := congrArg (fun p => (CocharacterDatum.coord p).hom c) (hx σ)
  change (CocharacterDatum.coord (Lie.affineMap G (sigma σ) x)).hom c = _ at hc
  rw [CocharacterDatum.coord_affineMap] at hc
  exact hc

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

omit [NumberField F] in
/-- An inner form of a quasi-split group is connected reductive. -/
theorem reductive_of_chart (D : TwistedInnerForm θ L) : IsConnectedReductive G :=
  IsConnectedReductive.of_fieldExtension (K := AlgebraicClosure F)
    (IsConnectedReductive.of_iso D.groupIso
      L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure)

/-- The group isomorphism of the chart is surjective on geometric adelic points. -/
theorem psiAdelic_surjective : Function.Surjective D.psiAdelic := by
  intro x
  let y := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)).symm x
  refine ⟨Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)
    (y ≫ D.groupIso.inv.hom.hom), ?_⟩
  have hi : D.groupIso.inv.hom.hom ≫ D.groupIso.hom.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) D.groupIso.inv_hom_id
  rw [psiAdelic_apply, MulEquiv.symm_apply_apply, Category.assoc, hi, Category.comp_id]
  exact MulEquiv.apply_symm_apply _ _

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The comparison in `specSigma_extend` for an arbitrary geometric adelic point.
The new point on the right is its Galois transform. -/
theorem specSigma_action (σ : Gal F) (y : WidePoints G) :
    ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op).left ≫
        ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
          y).left =
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
          (action G σ y)).left ≫ galPullback G σ := by
  have hfst (y : WidePoints G) : ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
      y).left ≫ pullback.fst G.X.hom (toAlgebraicClosure F) = y.left := by
    have h := Lie.affineBaseChangeEquiv_left F (AlgebraicClosure F) G (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm y)
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  have hsnd (y : WidePoints G) : ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
      y).left ≫ pullback.snd G.X.hom (toAlgebraicClosure F) =
      ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F)))).hom :=
    Over.w _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, galPullback_fst, hfst, hfst]
    rfl
  · rw [Category.assoc, Category.assoc, galPullback_snd, reassoc_of% (hsnd (action G σ y)), hsnd]
    exact specSigma_structure σ

/-- Galois equivariance up to conjugation by the inverse of the inner cochain,
extending `psiAdelic_action_extend` to arbitrary geometric adelic points. -/
theorem psiAdelic_action (σ : Gal F) (y : WidePoints G) :
    action L.group σ (D.psiAdelic y) =
      (diagonal L.group (D.u σ))⁻¹ * D.psiAdelic (action G σ y) * diagonal L.group (D.u σ) := by
  have hc : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      ((overClosure L.group).constantPoint ((geomEquiv L.group).symm (D.u σ))⁻¹
        ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F))))) =
      (diagonal L.group (D.u σ))⁻¹ := by
    rw [← map_inv (geomEquiv L.group).symm, affineBaseChangeEquiv_constantPoint, map_inv]
  have key : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm (action G σ y) ≫
        D.groupIso.hom.hom.hom ≫
          ((overClosure L.group).innerIso ((geomEquiv L.group).symm (D.u σ))⁻¹).hom.hom.hom) =
      (diagonal L.group (D.u σ))⁻¹ * D.psiAdelic (action G σ y) * diagonal L.group (D.u σ) := by
    rw [← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv, hc, inv_inv]
    rfl
  rw [← key, ← galConj_groupIso D D.reductive_of_chart σ]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left]
  change ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op).left ≫
    (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm y ≫
        D.groupIso.hom.hom.hom)).left = _
  have h1 : (galConj σ D.groupIso.hom.hom.hom).left ≫
      pullback.fst L.group.X.hom (algebraBaseMap F (AlgebraicClosure F)) =
      galPullback G σ ≫ D.groupIso.hom.hom.hom.left ≫
        pullback.fst L.group.X.hom (algebraBaseMap F (AlgebraicClosure F)) :=
    galConj_fst σ _
  rw [Lie.affineBaseChangeEquiv_left, Over.comp_left, Over.comp_left]
  simp only [Category.assoc]
  rw [h1, reassoc_of% (specSigma_action (G := G) σ y)]

end

omit [NumberField F] in
/-- The twisted descent identity at the rational origin. -/
theorem action_origin (σ : Gal F) :
    σ • D.origin = (D.u σ)⁻¹ * D.z σ * D.origin * geomAut L.twist (D.u σ) := by
  have h := D.space_descent σ 1
  rw [smul_one, chartMap, map_one, one_mul] at h
  change D.origin = (D.z σ)⁻¹ *
    (((D.u σ)⁻¹)⁻¹ * (σ • D.origin) * geomAut L.twist (D.u σ)⁻¹) at h
  rw [inv_inv, map_inv] at h
  have he := congrArg (fun x => (D.u σ)⁻¹ * D.z σ * x * geomAut L.twist (D.u σ)) h
  rw [he]
  group

/-- Descent identity for the full chart on geometric adelic points. -/
theorem action_chart (σ : Gal F) (y : WidePoints G) :
    action L.group σ (D.psiAdelic y * diagonal L.group D.origin) =
      diagonal L.group ((D.u σ)⁻¹ * D.z σ) *
        (D.psiAdelic (action G σ y) * diagonal L.group D.origin) *
          diagonal L.group (geomAut L.twist (D.u σ)) := by
  have hz : Commute (diagonal L.group (D.z σ)) (D.psiAdelic (action G σ y)) :=
    D.z_central σ _ ((algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft :
        AlgebraicClosure F →ₐ[F] GeomAdeles F)).op) _
  rw [map_mul, psiAdelic_action, action_diagonal_smul, action_origin]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc _ (diagonal L.group (D.z σ)) _, ← hz.eq, mul_assoc]

end TwistedInnerForm

/-- The adelic chart has as image exactly the points with the prescribed
Galois transformation law. The chart and the diagonal map are injective. -/
theorem adelicChartDescent : AdelicChartDescentStatement.{u} := by
  intro F _ _ G θ L D
  have := D.reductive_of_chart.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ σ
    rw [D.phiAdelic_eq, D.action_chart, action_extend]
  · intro g hg
    obtain ⟨y, hy⟩ := D.psiAdelic_surjective (g * (diagonal L.group D.origin)⁻¹)
    have he : D.psiAdelic y * diagonal L.group D.origin = g := by
      rw [hy, inv_mul_cancel_right]
    have hfix (σ : Gal F) : action G σ y = y := by
      have h := hg σ
      rw [← he, D.action_chart] at h
      exact D.psiAdelic_injective (mul_right_cancel (mul_left_cancel (mul_right_cancel h)))
    obtain ⟨δ, hδ⟩ := exists_extend_of_fixed y hfix
    exact ⟨δ, by rw [D.phiAdelic_eq, hδ, he]⟩
  · intro δ δ' h
    rw [D.phiAdelic_eq, D.phiAdelic_eq] at h
    have hinj : Function.Injective (extend G) :=
      CocharacterDatum.affineMap_injective (G := G) _
        (Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective)
    exact hinj (D.psiAdelic_injective (mul_right_cancel h))
  · exact CocharacterDatum.affineMap_injective (G := L.group) _
      (Algebra.TensorProduct.includeLeft_injective
        (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F))

end Langlands.Stabilization.TwistedElliptic

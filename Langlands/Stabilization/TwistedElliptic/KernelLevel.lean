import Langlands.Stabilization.TwistedElliptic.KernelTensor
import Langlands.Stabilization.TwistedElliptic.TateBijective
import Langlands.Stabilization.TwistedElliptic.IdeleValueMap
import Langlands.Stabilization.TwistedElliptic.ThreeToriKernel

/-! # Finite-level coordinates for the first two terms of a three-torus cycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Representation
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.KernelLevel

open GroupScheme Global ClassFieldTheory.Global Adelic GroupScheme.TorusPointsTensorGalois
open Endoscopy.LocalDuality

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

abbrev Level (F : Type u) [Field F] := FiniteGaloisIntermediateField F (AlgebraicClosure F)

variable {F : Type u} [Field F] [NumberField F]
    {U V : CommGroupScheme (Spec (CommRingCat.of F))} (f : U.toGrp ⟶ V.toGrp)
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

abbrev Split (U : CommGroupScheme (Spec (CommRingCat.of F))) (K : Type u) [Field K] [Algebra F K] :=
  IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp

abbrev res : Gal F →* Gal(E/F) := AlgEquiv.restrictNormalHom E

omit [NumberField F] [NumberField E] in
theorem res_surj : Function.Surjective (res E) := AlgEquiv.restrictNormalHom_surjective _

omit [NumberField F] [NumberField E] in
theorem res_lc [FiniteDimensional F E] : IsLocallyConstant (res E) :=
  isLocallyConstant_restrictNormal E

abbrev tensor (U : CommGroupScheme (Spec (CommRingCat.of F)))
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] : Rep.{u} Tate.IntegralScalar.{u} Gal(E/F) :=
  relativeIdeleClassRepresentation F E ⊗ latticeRepresentation F E U

variable (hs : Split U E) (ht : Split V E)

/-- Evaluation written multiplicatively. -/
abbrev value (v : tensor U E) := (tensorValue U E hs v).toMul

omit [IsGalois F E] in
theorem value_add (x y : tensor U E) : value E hs (x+y) = value E hs x * value E hs y := by
  simp only [value, map_add, toMul_add]

omit [IsGalois F E] in
theorem value_sub (x y : tensor U E) : value E hs (x-y) = value E hs x / value E hs y := by
  simp only [value, map_sub, toMul_sub]

omit [IsGalois F E] in
theorem value_inj (hU : IsTorus U.toGrp) : Function.Injective (value E hs) := by
  have := SplittingAssembly.isAffine_of_isTorus _ hU
  exact Additive.toMul.injective.comp (tensorValue_injective U E hs)

theorem value_act (σ : Gal F) (x : tensor U E) :
    value E hs ((tensor U E).ρ (res E σ) x) = classAction U σ (value E hs x) :=
  congrArg Additive.toMul (tensorValue_rho U E hs _ σ
    (fun a => (AlgEquiv.restrictNormal_commutes σ E a).symm) x)

/-- The map on cocharacters of the first arrow of the complex. -/
def post (K : Type u) [Field K] [Algebra F K] :
    latticeRepresentation F K U ⟶ latticeRepresentation F K V :=
  let p : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U) →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj V) :=
    AddMonoidHom.mk' (fun ν => ν ≫ baseMap f K) (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)
  Rep.ofHom ((p.toIntLinearMap.restrictScalars Tate.IntegralScalar.{u}).intertwiningMap_of_isIntertwiningMap _ _
    (fun g ν => (cocharacterLattice.galoisRepresentation_postcompose F K (Additive.ofMul f) g ν).symm))

abbrev push : tensor U E ⟶ tensor V E := 𝟙 (relativeIdeleClassRepresentation F E) ⊗ₘ post f E

theorem value_push (w : tensor U E) : value E ht ((push f E).hom w) = classMap f (value E hs w) := by
  induction w using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨b, rfl⟩ := classProj_surjective E c
    obtain ⟨b, rfl⟩ : ∃ b' : Ideles E, Additive.ofMul b' = b := ⟨b.toMul,rfl⟩
    change value E ht (classProj E (Additive.ofMul b) ⊗ₜ[Tate.IntegralScalar.{u}] (post f E).hom x) = _
    simp only [value, classProj_apply, tensorValue_tmul, toMul_ofMul]
    exact (classMap_ideleValue f E x b).symm
  | add w z hw hz => rw [map_add, value_add, value_add, map_mul, hw, hz]

section Coordinates

variable (D : ThreeTori F)

/-- Image of the geometric source in the coinvariants of the middle lattice. -/
def image : Submodule ℤ (Coinvariants (latticeAction D.B)) :=
  LinearMap.range ((Coinvariants.mk (latticeAction D.B)).comp
    (post D.f (AlgebraicClosure F)).hom.toLinearMap.toAddMonoidHom.toIntLinearMap)

abbrev Target := Coinvariants (latticeAction D.B) ⧸ image D
abbrev Bound := Submodule.torsion ℤ (Target D)

theorem finite_bound : Finite (Bound D) := by
  obtain ⟨L,hL⟩ := exists_finiteGalois_isSplitTorus D.B D.torusB
  have hs := isSplitTorus_tower D.B L (AlgebraicClosure F) (hL L le_rfl)
  have : Module.Finite Tate.IntegralScalar.{u} (latticeRepresentation F (AlgebraicClosure F) D.B) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F _ _ hs
  have : Module.Finite ℤ (X D.B) := Module.Finite.trans Tate.IntegralScalar.{u} (latticeRepresentation F (AlgebraicClosure F) D.B)
  have : Module.Finite ℤ (Coinvariants (latticeAction D.B)) :=
    Module.Finite.of_surjective _ (Coinvariants.mk_surjective (latticeAction D.B))
  exact Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion

/-- The level-independent target of the middle cocharacter. -/
def coord : latticeRepresentation F E D.B →+ Target D :=
  (image D).mkQ.toAddMonoidHom.comp ((Coinvariants.mk (latticeAction D.B)).toAddMonoidHom.comp
    (cocharacterLattice.towerExtension F E (AlgebraicClosure F) D.B))

omit [NumberField F] [NumberField E] [IsGalois F E] in
theorem coord_post (x : latticeRepresentation F E D.A) : coord E D ((post D.f E).hom x) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨cocharacterLattice.towerExtension F E (AlgebraicClosure F) D.A x, ?_⟩
  exact congrArg (Coinvariants.mk (latticeAction D.B))
    (towerExtension_comp F E (AlgebraicClosure F) (Additive.ofMul D.f) x).symm

variable (hA : Split D.A E) (hB : Split D.B E)

omit [NumberField F] [NumberField E] in
include hB in
theorem coord_galois (g : Gal(E/F)) (x : latticeRepresentation F E D.B) :
    coord E D ((latticeRepresentation F E D.B).ρ g x) = coord E D x := by
  obtain ⟨σ,rfl⟩ := res_surj E g
  apply congrArg (image D).mkQ
  refine (congrArg (Coinvariants.mk (latticeAction D.B))
    (cocharacterLattice.towerExtension_galois F E (AlgebraicClosure F) D.B hB _ σ
      (fun a => (AlgEquiv.restrictNormal_commutes σ E a).symm) x)).trans ?_
  exact Coinvariants.mk_self_apply _ _ _

omit [NumberField F] [NumberField E] in
include hB in
theorem coord_torsion [Fintype Gal(E/F)] (x : latticeRepresentation F E D.B)
    (s : latticeRepresentation F E D.A) (hn : (latticeRepresentation F E D.B).ρ.norm x =
      (post D.f E).hom s) : coord E D x ∈ Bound D := by
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨(Fintype.card Gal(E/F) : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change (Fintype.card Gal(E/F) : ℤ) • coord E D x = 0
  have he := (congrArg (coord E D) hn).trans (coord_post E D s)
  simpa only [Representation.norm, LinearMap.sum_apply, map_sum, coord_galois E D hB, Finset.sum_const,
    Finset.card_univ, natCast_zsmul] using he

omit [NumberField F] [NumberField E] in
include hA hB in
theorem coord_kernel (x : latticeRepresentation F E D.B) (hx : coord E D x = 0) :
    ∃ t : latticeRepresentation F E D.A,
      Coinvariants.mk (integralAction (latticeRepresentation F E D.B)) (x - (post D.f E).hom t) = 0 := by
  let e := latticeTower D.B E (AlgebraicClosure F) hB
  let ρ := integralAction (latticeRepresentation F E D.B)
  let τ := latticeAction D.B
  have he (σ : Gal F) (y : latticeRepresentation F E D.B) : e (ρ (res E σ) y) = τ σ (e y) :=
    cocharacterLattice.towerExtension_galois F E (AlgebraicClosure F) D.B hB _ σ
      (fun a => (AlgEquiv.restrictNormal_commutes σ E a).symm) y
  let l := Coinvariants.lift τ (Coinvariants.mk ρ ∘ₗ e.symm.toAddEquiv.toAddMonoidHom.toIntLinearMap)
    (by
      intro σ
      apply LinearMap.ext
      intro y
      obtain ⟨z,rfl⟩ := e.surjective y
      change Coinvariants.mk ρ (e.symm (τ σ (e z))) = Coinvariants.mk ρ (e.symm (e z))
      rw [← he, e.symm_apply_apply, e.symm_apply_apply, Coinvariants.mk_self_apply])
  have hm : Coinvariants.mk τ (e x) ∈ image D := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨z,hz⟩ := hm
  obtain ⟨t,rfl⟩ := (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) D.A hA).2 z
  have hp : Coinvariants.mk τ (e ((post D.f E).hom t)) = Coinvariants.mk τ (e x) :=
    (congrArg (Coinvariants.mk τ) (towerExtension_comp F E (AlgebraicClosure F)
      (Additive.ofMul D.f) t)).trans hz
  have heq : Coinvariants.mk ρ (e.symm (e ((post D.f E).hom t))) =
      Coinvariants.mk ρ (e.symm (e x)) := congrArg l hp
  rw [e.symm_apply_apply, e.symm_apply_apply] at heq
  exact ⟨t, by rw [map_sub, heq, sub_self]⟩

end Coordinates

end Langlands.Stabilization.TwistedElliptic.KernelLevel

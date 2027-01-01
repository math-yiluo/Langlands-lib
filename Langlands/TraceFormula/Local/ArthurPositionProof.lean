import Langlands.TraceFormula.Local.ArthurPositionStatement
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.Rational.SemigroupIntersectionGeometry
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.FixedTangent

/-! # General position by excluding the adjoint spectrum -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w

namespace ArthurPosition

section Groups

variable {F : Type u} [Field F] [CharZero F]
  {G H K : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/-- The twisted centralizer in an affine group locally of finite type over a field of
characteristic zero has a smooth affine model. -/
theorem exists_centralizer [LocallyOfFiniteType G.X.hom] (θ : G ≅ G) (p : rationalPoints G) :
    Nonempty (PointCentralizer θ p) := by
  obtain ⟨Z, i, hr, hi⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ p).hom
  let : IsAffineHom Z.X.hom := hi.isAffineHom
  let : LocallyOfFiniteType Z.X.hom := hi.locallyOfFiniteType
  let : Smooth Z.X.hom := affineCartierSmooth F Z inferInstance inferInstance
  exact ⟨⟨Z, i, hr⟩⟩

omit [CharZero F] in
/-- The neutral inclusion is closed for any representing model of the twisted centralizer. -/
theorem closed_neutral {θ : G ≅ G} {p : rationalPoints G} (C : PointCentralizer θ p) :
    IsClosedSubgroup (identityComponentι C.Z ≫ C.i) := by
  apply (IdentityComponent.isClosedSubgroup_identityComponentι C.Z).comp
  obtain ⟨Z, i, hr, hi⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ p).hom
  rw [← C.represents.isoOfIsRepresentedBy_hom_comp hr]
  refine IsClosedSubgroup.comp ?_ hi
  let e := C.represents.isoOfIsRepresentedBy hr
  have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso e.hom.hom.hom
  change IsClosedImmersion e.hom.hom.hom.left
  infer_instance

/-- A map from a smooth connected affine group lands in a closed subgroup if its
differential does. Cartier smoothness applies to the pullback of the subgroup. -/
theorem range_le [IsAffineHom H.X.hom] [Smooth H.X.hom] [ConnectedSpace H.X.left]
    [IsAffineHom K.X.hom] (j : H ⟶ G) (i : K ⟶ G) (hi : IsClosedSubgroup i)
    (h : LinearMap.range (Lie.targetMapLinear j F) ≤ LinearMap.range (Lie.targetMapLinear i F)) :
    SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  rw [← SubgroupFunctor.lie_eq_range _ F i hr] at h
  let f := subgroupIntersectionFst j i
  have hf : IsClosedSubgroup f := isClosedSubgroup_subgroupIntersectionFst j hi
  let : IsAffineHom (subgroupIntersection j i).X.hom := hf.isAffineHom
  let : LocallyOfFiniteType (subgroupIntersection j i).X.hom := hf.locallyOfFiniteType
  apply SubgroupFunctor.range_le_iff_comap_eq_top.mpr
  refine RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top f
    (hr.comap_subgroupIntersectionFst hi j) hf (affineCartierSmooth F _ inferInstance inferInstance) ?_
  rw [Submodule.eq_top_iff']
  exact fun x => h (LinearMap.mem_range_self (Lie.targetMapLinear j F) x)

omit [CharZero F] in
/-- A tangent vector comes from the neutral centralizer precisely when the twisted
adjoint differential fixes it. -/
theorem mem_neutral_iff {θ : G ≅ G} {p : rationalPoints G} (C : PointCentralizer θ p)
    (x : Additive (lieKernel G F)) :
    x ∈ neutralTangent C.i ↔
      adjointDifferential θ p x = x := by
  rw [← fixedTangent G θ p C.Z C.i C.represents, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, eq_comm]

end Groups

section Spectrum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Type} [Fintype T]

/-- No inverse restricted character is an eigenvalue near the identity off the walls. -/
theorem eventually_avoids (R : Finset E) (a : Submodule ℝ E) (χ : a → T → ℤ) (A : Module.End F V) :
    ∀ᶠ t in 𝓝[offRootWalls R a F χ] (1 : Torus F T),
      ∀ α ∈ (restrictedRoots a R).erase 0, ¬ A.HasEigenvalue (eval (χ α) t : F)⁻¹ := by
  rw [eventually_all_finset]
  intro α hα
  let f : Torus F T → F := fun t => (eval (χ α) t : F)⁻¹
  have hc : Continuous (fun t : Torus F T => eval (χ α) t) :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _
  have hc' : Continuous f := by
    exact (Units.continuous_val.comp hc).inv₀ fun t => Units.ne_zero _
  have h1 : f 1 = 1 := by simp [f, Endoscopy.Weighted.LogGerm.eval]
  have ht : Tendsto f (𝓝[offRootWalls R a F χ] 1) (𝓝 1) := by
    simpa only [h1] using (hc'.continuousAt (x := 1)).continuousWithinAt
      (s := offRootWalls R a F χ) |>.tendsto
  have hfin : ({b | A.HasEigenvalue b} \ {1}).Finite := A.finite_hasEigenvalue.sdiff
  have hs := hfin.isClosed.isOpen_compl
  filter_upwards [ht.eventually (hs.eventually_mem (by simp)), self_mem_nhdsWithin] with t ht he
  intro h
  have hne : (eval (χ α) t : F) ≠ 1 := by
    intro heq
    apply he α hα
    simp [perturbationBase, rootBase, heq]
  exact ht ⟨h, by simpa [f] using hne⟩

end Spectrum

end ArthurPosition

open ArthurPosition

set_option maxHeartbeats 600000 in
/-- General position for twisted Levi points in compatible split coordinates. -/
theorem arthurPosition : ArthurPositionStatement.{u,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ _ θ τ E _ _ _ R a T _ X hw p
  obtain ⟨_, hzero, π, hker, hweight⟩ := hw
  let P := X.A.parabolic X.A.base
  let i := P.levi ≫ P.incl
  have hi : IsClosedSubgroup i := P.leviClosed
  have : Mono i.hom.hom := hi.mono_overHom
  let D := Lie.targetMapLinear i F
  have hinj : Function.Injective D := Lie.targetMapLinear_injective i F
  refine ⟨exists_centralizer τ p, ?_⟩
  filter_upwards [eventually_avoids R a X.χ (adjointDifferential θ (X.A.point p))] with t ht
  refine ⟨exists_centralizer θ _, ?_⟩
  intro B C
  let : CommGroup (lieKernel (identityComponent B.Z) F) := lieKernelCommGroup _
  let : Module F (Additive (lieKernel (identityComponent B.Z) F)) := lieKernelModule _
  let : CommGroup (lieKernel (identityComponent C.Z) F) := lieKernelCommGroup _
  let : Module F (Additive (lieKernel (identityComponent C.Z) F)) := lieKernelModule _
  let j := identityComponentι B.Z ≫ B.i
  let k := identityComponentι C.Z ≫ C.i
  -- The fixed vectors at the perturbation come exactly from the fixed vectors in the Levi.
  have hl : LinearMap.range (Lie.targetMapLinear k F) =
      LinearMap.range (Lie.targetMapLinear (j ≫ i) F) := by
    rw [Lie.targetMapLinear_comp j i, LinearMap.range_comp]
    ext x
    change x ∈ neutralTangent C.i ↔ _
    rw [mem_neutral_iff C]
    constructor
    · intro hx
      -- A nonzero component would exhibit the inverse character as an eigenvalue.
      have hz : ∀ α ∈ (restrictedRoots a R).erase 0, π α x = 0 := by
        intro α hα
        by_contra hn
        apply ht α hα
        apply Module.End.hasEigenvalue_of_hasEigenvector (x := π α x)
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
        have he := hweight α hα p t x
        rw [hx] at he
        exact (inv_smul_eq_iff₀ (Units.ne_zero (eval (X.χ α) t))).mpr he |>.symm
      obtain ⟨y, rfl⟩ := hker x hz
      refine ⟨y, (mem_neutral_iff B y).mpr (hinj ?_), rfl⟩
      exact (hzero p t y).symm.trans hx
    · rintro ⟨y, hy, rfl⟩
      exact (hzero p t y).trans (congrArg D ((mem_neutral_iff B y).mp hy))
  -- Compare both neutral subgroups inside G, then lift the ambient inclusion through M.
  have hr : SubgroupFunctor.range k = SubgroupFunctor.range (j ≫ i) :=
    le_antisymm (range_le k (j ≫ i) ((closed_neutral B).comp hi) hl.le)
      (range_le (j ≫ i) k (closed_neutral C) hl.ge)
  have hki := hr.le.trans (SubgroupFunctor.range_comp_le j i)
  have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  refine ⟨⟨hrep.liftOfLE k hki, hrep.liftOfLE_comp k hki⟩, ?_⟩
  simpa only [j, i, P, k, Category.assoc] using hr

end Langlands.TraceFormula.Local

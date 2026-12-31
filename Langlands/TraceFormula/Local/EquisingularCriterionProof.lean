import Langlands.TraceFormula.Local.EquisingularCriterionStatement
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.Rational.SemigroupIntersectionGeometry
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.FixedTangent
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.JordanComponents.ClosedLift

/-! # The connected centralizer test for twisted equisingularity -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w

namespace EquisingularCriterion

section Linear

variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- If eigenvectors span the space, the kernel of the square is the kernel of the operator. -/
private theorem ker_square (W : Module.End F X) (h : ⨆ c, W.eigenspace c = ⊤)
    (x : X) (hx : W (W x) = 0) : W x = 0 := by
  let S := ⨆ c, ⨆ (_ : c ≠ 0), W.eigenspace c
  have hx' : W x ∈ W.eigenspace 0 := Module.End.mem_eigenspace_iff.mpr (by rw [hx, zero_smul])
  refine Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep W 0) (W x) hx' ?_
  have hm : x ∈ ⨆ c, W.eigenspace c := by rw [h]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun y => W y ∈ S) hm ?_ ?_ ?_
  · intro c y hy
    rw [Module.End.mem_eigenspace_iff.mp hy]
    by_cases hc : c = 0
    · rw [hc, zero_smul]; exact S.zero_mem
    exact S.smul_mem c (Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc hy))
  · rw [map_zero]; exact S.zero_mem
  · intro y z hy hz
    rw [map_add]; exact S.add_mem hy hz

/-- Test containment in `ker W` before and after multiplying a semisimple operator by a
commuting unipotent operator. Only the behavior of `A` at eigenvalue one enters the proof. -/
private theorem compare_fixed (A U W : Module.End F X)
    (ha : ∀ x, (LinearMap.id - A : Module.End F X) ((LinearMap.id - A : Module.End F X) x) = 0 →
      (LinearMap.id - A : Module.End F X) x = 0)
    (hu : IsNilpotent (U - LinearMap.id : Module.End F X))
    (hw : ∀ x, W (W x) = 0 → W x = 0)
    (au : ∀ x, A (U x) = U (A x)) (aw : ∀ x, A (W x) = W (A x))
    (uw : ∀ x, U (W x) = W (U x)) :
    (∀ x, U (A x) = x → W x = 0) ↔ (∀ x, A x = x → W x = 0) := by
  let N : Module.End F X := U - LinearMap.id
  obtain ⟨n, hn⟩ := hu
  have nil (x : X) : (N ^ n) x = 0 := by rw [show N ^ n = 0 from hn]; rfl
  have an (x : X) : A (N x) = N (A x) := by
    simp only [N, LinearMap.sub_apply, LinearMap.id_apply, map_sub, au]
  constructor
  · intro h x hx
    have e := nil x
    clear nil hn
    induction n generalizing x with
    | zero => rw [pow_zero, Module.End.one_apply] at e; rw [e, map_zero]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at e
      have hz := ih (N x) (by rw [an, hx]) e
      apply hw
      apply h
      rw [aw, hx, uw]
      simpa only [N, LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_eq_zero] using hz
  · intro h x hx
    apply h
    have e := nil x
    clear nil hn h
    induction n generalizing x with
    | zero => rw [pow_zero, Module.End.one_apply] at e; rw [e, map_zero]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at e
      have he : A (N x) = x - A x := by rw [an]; exact congrArg (· - A x) hx
      have hz := ih (N x) (by rw [he, map_sub, hx]; rfl) e
      have hf : A (x - A x) = x - A x := by rw [← he, hz, hz]
      have hh := ha x (by simp only [LinearMap.sub_apply, LinearMap.id_apply, hf, sub_self])
      exact (sub_eq_zero.mp hh).symm

private theorem nilpotent_of_matrix {d : ℕ} (e : X ≃ₗ[F] (Fin d → F)) (U : Module.End F X)
    (B : Matrix (Fin d) (Fin d) F) (he : ∀ x, e (U x) = B *ᵥ e x)
    (hu : IsNilpotent (B - 1)) : IsNilpotent (U - LinearMap.id : Module.End F X) := by
  obtain ⟨n, hn⟩ := hu
  refine ⟨n, LinearMap.ext fun x => e.injective ?_⟩
  have hp (m : ℕ) : e (((U - LinearMap.id : Module.End F X) ^ m) x) =
      (B - 1) ^ m *ᵥ e x := by
    induction m with
    | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Matrix.one_mulVec]
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        map_sub, he, ih, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hp, hn, Matrix.zero_mulVec, LinearMap.zero_apply, map_zero]

end Linear

section Groups

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [CharZero F]
  {G H K : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/-- Compare a connected smooth subgroup to a closed subgroup by taking their
intersection. Cartier smoothness makes the tangent test conclusive. -/
private theorem range_le [IsAffineHom H.X.hom] [Smooth H.X.hom] [ConnectedSpace H.X.left]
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
private theorem mem_neutral_iff {θ : G ≅ G} {p : rationalPoints G} (C : PointCentralizer θ p)
    (x : Additive (lieKernel G F)) :
    x ∈ neutralTangent C.i ↔
      adjointDifferential θ p x = x := by
  rw [← fixedTangent G θ p C.Z C.i C.represents, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, eq_comm]

/-- Containment of the connected centralizer in a closed subgroup can be tested
on the fixed vectors of the differential. -/
private theorem contains_iff [IsAffineHom H.X.hom] {θ : G ≅ G} {p : rationalPoints G}
    (C : PointCentralizer θ p) (i : H ⟶ G) (hi : IsClosedSubgroup i) :
    (∃ j : identityComponent C.Z ⟶ H, j ≫ i = identityComponentι C.Z ≫ C.i) ↔
      ∀ x, adjointDifferential θ p x = x → x ∈ LinearMap.range (Lie.targetMapLinear i F) := by
  let : CommGroup (lieKernel (identityComponent C.Z) F) := lieKernelCommGroup _
  let : Module F (Additive (lieKernel (identityComponent C.Z) F)) := lieKernelModule _
  let k := identityComponentι C.Z ≫ C.i
  constructor
  · rintro ⟨j, hj⟩ x hx
    have he : x ∈ LinearMap.range (Lie.targetMapLinear k F) := (mem_neutral_iff C x).mpr hx
    rw [show k = j ≫ i from hj.symm, Lie.targetMapLinear_comp] at he
    exact LinearMap.range_comp_le_range _ _ he
  · intro h
    have hr := range_le k i hi (fun x hx => h x ((mem_neutral_iff C x).mp hx))
    have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
    exact ⟨hrep.liftOfLE k hr, hrep.liftOfLE_comp k hr⟩

open Langlands.AlgebraicGeometry.PointTopology in
set_option maxHeartbeats 1000000 in
omit [CharZero F] in
private theorem nilpotent_adjoint [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (i : H ⟶ G)
    {y : rationalPoints H} (hy : IsUnipotentRational y) :
    IsNilpotent (Lie.targetMapLinear (G.innerIso (rationalPoints.map i y)).hom F -
      LinearMap.id : Module.End F (Additive (lieKernel G F))) := by
  let c := Lie.finiteCoordinates G
  let e := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  let g := rationalPoints.map i y
  let U := Lie.targetMapLinear (G.innerIso g).hom F
  have hg : G.constantPoint g (ringTest F F) = rationalPointEquiv F G.X g := by
    apply RingPoint.ext
    change (ringTest F F).hom ≫ g.left = (rationalPointEquiv F G.X g).left
    rw [rationalPointEquiv_left]
    change Spec.algebraMap F F ≫ g.left = g.left
    simp [Spec.algebraMap]
  have he (x : Additive (lieKernel G F)) : e (U x) = (ρ.rationalMatrix g).val *ᵥ e x := by
    dsimp only [U]
    rw [Lie.targetMapLinear_innerIso, JordanComponents.rationalMatrix_eq_affineMatrix, ← hg]
    exact (Lie.adjointRepresentation_affineAction c (CommAlgCat.of F F)
      (G.constantPoint g (ringTest F F)) x).symm
  have hρ : (MatrixRepresentation.rationalMatrix (i ≫ ρ)) y = ρ.rationalMatrix g := by
    rw [MatrixRepresentation.rationalMatrix_apply, MatrixRepresentation.rationalMatrix_apply,
      Grp.comp_hom_hom, ← Category.assoc]
    rfl
  have hu := hy _ (i ≫ ρ)
  rw [hρ] at hu
  exact nilpotent_of_matrix e U _ he hu

open scoped Lie.FieldLie

/-- The image of the Levi tangent is the kernel of the grading operator.
Automorphisms fixing the cocharacter commute with this operator. -/
private theorem grading [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] (i : H ⟶ G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hi : (Dynamic.centralizer χ).IsRepresentedBy i) :
    ∃ W : Module.End F (Additive (lieKernel G F)),
      (∀ x, x ∈ LinearMap.range (Lie.targetMapLinear i F) ↔ W x = 0) ∧
      (∀ x, W (W x) = 0 → W x = 0) ∧
      ∀ f : G ⟶ G, χ ≫ f = χ → ∀ x, Lie.targetMapLinear f F (W x) =
        W (Lie.targetMapLinear f F x) := by
  let Y := Lie.cocharacterLieVector χ
  let W : Module.End F (Additive (lieKernel G F)) := LieAlgebra.ad F _ Y
  refine ⟨W, ?_, ker_square W ?_, ?_⟩
  · intro x
    rw [← SubgroupFunctor.lie_eq_range _ F i hi, SubgroupFunctor.mem_lie,
      Lie.mem_dynamicCentralizer_iff_mem_weightSpace_zero, Lie.mem_weightSpace_powerHom_iff,
      Int.cast_zero, zero_smul]
    rfl
  · rw [eq_top_iff, ← Lie.iSup_weightSpace_powerHom_eq_top χ]
    refine iSup_le fun n => le_trans ?_ (le_iSup (fun c => W.eigenspace c) (n : F))
    exact fun x hx => Module.End.mem_eigenspace_iff.mpr
      ((Lie.mem_weightSpace_powerHom_iff χ n x).mp hx)
  · intro f hf x
    have he : Lie.targetMapLinear f F Y = Y := by
      apply Additive.toMul.injective
      apply Subtype.ext
      change ((Lie.gmInfinitesimal 1).val ≫ χ.hom.hom) ≫ f.hom.hom =
        (Lie.gmInfinitesimal 1).val ≫ χ.hom.hom
      rw [Category.assoc, ← Grp.comp_hom_hom, hf]
    change Lie.targetMapLinear f F ⁅Y, x⁆ = ⁅Y, Lie.targetMapLinear f F x⁆
    rw [Lie.targetMapLinear_lie, he]

end Groups

section Levi

variable {F : Type u} [Field F] [TopologicalSpace F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000 in
private theorem compare_centralizers (L : LeviCoordinates θ τ) {p y s : rationalPoints M}
    (hp : p = y * s) (hy : IsUnipotentRational y)
    (hf : y ≫ (adjointAt τ s).hom.hom.hom = y)
    (S : SemisimpleModel θ (L.chart.j s)) (C : PointCentralizer θ (L.chart.j p)) :
    (∃ j : identityComponent C.Z ⟶ M, j ≫ L.levi ≫ L.incl = identityComponentι C.Z ≫ C.i) ↔
      ∃ j : identityComponent S.Z ⟶ M, j ≫ L.levi ≫ L.incl = identityComponentι S.Z ≫ S.i := by
  let : IsAffineHom G.X.hom := L.reductive.isAffineHom
  let : IsAffineHom M.X.hom := L.rational.isConnectedReductive.isAffineHom
  let i := L.levi ≫ L.incl
  let g := rationalPoints.map i y
  let a := (adjointAt θ (L.chart.j s)).hom
  let b := (G.innerIso g).hom
  have hg : g ≫ a.hom.hom = g := by
    change (y ≫ i.hom.hom) ≫ a.hom.hom = y ≫ i.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, show i ≫ a = (adjointAt τ s).hom ≫ i
      from (L.leviSquare s).symm, Grp.comp_hom_hom, ← Category.assoc, hf]
  have hab : b ≫ a = a ≫ b := by
    have h := innerIso_hom_comp a g
    rw [hg] at h
    exact h
  have hp' : (adjointAt θ (L.chart.j p)).hom = a ≫ b := by
    have he : L.chart.j p = g * L.chart.j s := by
      rw [hp, L.origin, L.origin, map_mul, mul_assoc, L.points y]
    dsimp only [a, b, adjointAt, Iso.trans_hom]
    rw [he, innerIso_mul_hom, Category.assoc]
  obtain ⟨ψ, hc, he, hpar⟩ := L.exists_invariantCocharacter
  let χ := ψ ≫ i
  have ha : χ ≫ a = χ := by
    have hs : ψ ≫ (adjointAt τ s).hom = ψ := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, he, hc.comp_innerIso_hom]
    dsimp only [χ, i, a]
    rw [Category.assoc, ← L.leviSquare s, ← Category.assoc, hs]
  have hb : χ ≫ b = χ := by
    change (ψ ≫ i) ≫ (G.innerIso (y ≫ i.hom.hom)).hom = ψ ≫ i
    rw [Category.assoc, ← innerIso_hom_comp i y, ← Category.assoc, hc.comp_innerIso_hom]
  obtain ⟨W, hker, hw, comm⟩ := grading i χ (L.leviRepresents ψ hpar)
  let A := Lie.targetMapLinear a F
  let U := Lie.targetMapLinear b F
  have hau (x : Additive (lieKernel G F)) : A (U x) = U (A x) := by
    dsimp only [A, U]
    rw [← targetMapLinear_comp_apply, hab, targetMapLinear_comp_apply]
  have hcomp := compare_fixed A U W
    (S.semisimple.ker_displacement L.reductive L.finiteOrder)
    (nilpotent_adjoint i hy) hw hau (comm a ha) (comm b hb)
  refine (contains_iff C i L.leviClosed).trans (Iff.trans ?_
    (contains_iff (PointCentralizer.ofSemisimple S) i L.leviClosed).symm)
  simp only [hker, adjointDifferential, hp', targetMapLinear_comp_apply]
  exact hcomp

end Levi

end EquisingularCriterion

/-- MW II.1.2(1), for a twisted rational Jordan decomposition. -/
theorem equisingularCriterion : EquisingularCriterionStatement.{u,v,w} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ _ θ τ I _ V _ _ _ D p J C
  refine EquisingularCriterion.compare_centralizers (D.parabolic D.base)
    J.jordan J.unipotent ?_ J.ambient C
  apply (mem_endomorphismFixedSubgroup _ _).mp
  rw [← J.levi.represents.2, SubgroupFunctor.mem_range]
  refine ⟨J.u ≫ (identityComponentι J.levi.Z).hom.hom, ?_⟩
  change _ = J.u ≫ (identityComponentι J.levi.Z ≫ J.levi.i).hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

end Langlands.TraceFormula.Local

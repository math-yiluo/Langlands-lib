import Langlands.Stabilization.TwistedElliptic.AdelicAdaptedParameters
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension

/-! # Comparing adapted tangent families after extending scalars -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.Lie Global.LocalModularCharacter AdelicPair

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] chartLieKernelCommGroup chartLieKernelModule kernelAddCommMonoid

variable {F K E : Type u} [Field F] [NontriviallyNormedField K] [Algebra F K]
  [CommRing E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  {B H : GroupScheme (Spec (CommRingCat.of F))} {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom B.X.hom] [IsAffineHom H.X.hom] [IsAffineHom Z.toGrp.X.hom]
  {κ : Z.toGrp ⟶ B} {π : B ⟶ H} {n m d k : ℕ}

local notation "extK" => AlgHom.restrictScalars F (Algebra.ofId K E)

private theorem relatedBy_lie (ρ : MatrixRepresentation B (Fin n))
    (x y : Fin d → Additive (lieKernel B K)) (g : Lie.AffinePoints B E)
    (Q : Matrix (Fin d) (Fin d) E)
    (he : ∀ i, adjoint B E g (lieKernelMapLinear B extK (x i)) =
      ∑ j, Q j i • lieKernelMapLinear B extK (y j)) :
    RelatedBy Q (fun i => ρ.kernelDifferential K (x i))
      (fun i => ρ.kernelDifferential K (y i)) := by
  have hn (z : Additive (lieKernel B K)) :
      (algebraMap K E).mapMatrix (ρ.kernelDifferential K z) =
        ρ.kernelDifferential E (lieKernelMapLinear B extK z) :=
    (ρ.tangentMatrix_naturality extK z.toMul).symm
  refine ⟨ρ.affineMatrix (CommAlgCat.of F E) g, fun i => ?_⟩
  have hc (z : Additive (lieKernel B E)) :
      ρ.kernelDifferential E (adjoint B E g z) =
        (ρ.affineMatrix (CommAlgCat.of F E) g).val * ρ.kernelDifferential E z *
          ((ρ.affineMatrix (CommAlgCat.of F E) g)⁻¹).val :=
    ρ.tangentMatrix_conjugation E g z.toMul
  simp only [combine, hn, ← hc, he, map_sum, map_smul]

private theorem kernel_expansion (h : CentralSequence κ π) (ht : IsTorus Z.toGrp)
    (z : RegularParameters Z.toGrp K k) (y : Additive (lieKernel B E))
    (hy : targetMapLinear π E y = 0) :
    ∃ a : Fin k → E, ∑ l, a l • lieKernelMapLinear B extK
      (targetMapLinear κ K (z.tangent (Pi.single l 1))) = y := by
  let ZK := (GroupScheme.baseChange (algebraBaseMap F K)).obj Z.toGrp
  have hr := ht.isConnectedReductive_of_fieldSplitting.isReductive.baseChange (algebraBaseMap F K)
  have : IsAffineHom ZK.X.hom := hr.isAffineHom
  have : Smooth ZK.X.hom := hr.smooth
  let e := kernelBaseChangeLinearEquiv F K Z.toGrp K
  let e' := kernelBaseChangeLinearEquiv F K Z.toGrp E
  let b := (Pi.basisFun K (Fin k)).map (z.tangent.trans e.symm)
  let c := (kernelBaseChangeBasis ZK E b).map e'
  have hc (l : Fin k) : c l = lieKernelMapLinear Z.toGrp extK (z.tangent (Pi.single l 1)) := by
    rw [show c l = e' (kernelBaseChangeBasis ZK E b l) from rfl,
      kernelBaseChangeBasis_apply]
    change kernelBaseChangeLinearEquiv F K Z.toGrp E _ = _
    rw [kernelBaseChangeLinearEquiv_naturality]
    change lieKernelMapLinear Z.toGrp extK (e (b l)) = _
    simp only [b, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  have hy' : y ∈ LinearMap.range (targetMapLinear κ E) := by
    rw [← h.lie_exact_algebra, LinearMap.mem_ker]
    exact hy
  obtain ⟨w,rfl⟩ := hy'
  refine ⟨fun l => c.repr w l, ?_⟩
  have hw := congrArg (targetMapLinear κ E) (c.sum_repr w)
  simpa only [map_sum, map_smul, hc, lieKernelHomLinear_map] using hw

variable {I J : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom I.X.hom] [IsAffineHom J.X.hom]
  [LocallyOfFiniteType I.X.hom] [LocallyOfFiniteType J.X.hom]
  {i : I ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj H}
  {j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj H}

private theorem comparison_lie (v : RegularParameters I K d) (w : RegularParameters J K d)
    (g : Lie.AffinePoints H E) (e : Additive (lieKernel I E) ≃ₗ[E] Additive (lieKernel J E))
    (he : ∀ x, adjoint H E g (modelLie i E x) = modelLie j E (e x)) (l : Fin d) :
    adjoint H E g (lieKernelMapLinear H extK (modelLie i K (v.basis l))) =
      ∑ s, v.comparison w e s l • lieKernelMapLinear H extK (modelLie j K (w.basis s)) := by
  let b := kernelBaseChangeBasis J E w.basis
  let c := (kernelBaseChangeBasis I E v.basis).map e
  have h := congrArg (modelLie j E) (b.sum_repr (c l))
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [← modelLie_map, he]
  simp_rw [← modelLie_map]
  simpa only [RegularParameters.comparison, Module.Basis.toMatrix_apply, b, c,
    Module.Basis.map_apply, kernelBaseChangeBasis_apply] using h.symm

/-- An identification of the quotient models by conjugation determines the
same determinant ratio for both pairs of tangent families. -/
theorem AdaptedTangents.related {v : RegularParameters I K d} {w : RegularParameters J K d}
    {z : RegularParameters Z.toGrp K k} {ρ : MatrixRepresentation B (Fin n)}
    {τ : MatrixRepresentation H (Fin m)}
    {X X' : Fin (k+d) → Matrix (Fin n) (Fin n) K} {Y Y' : Fin d → Matrix (Fin m) (Fin m) K}
    (hx : AdaptedTangents κ π i ρ τ z v X Y) (hy : AdaptedTangents κ π j ρ τ z w X' Y')
    (h : CentralSequence κ π) (ht : IsTorus Z.toGrp)
    (g : Lie.AffinePoints B E) (e : Additive (lieKernel I E) ≃ₗ[E] Additive (lieKernel J E))
    (he : ∀ x, adjoint H E (g ≫ π.hom.hom) (modelLie i E x) = modelLie j E (e x)) :
    ∃ (A : Matrix (Fin k) (Fin d) E) (Q : Matrix (Fin d) (Fin d) E),
      RelatedBy (kernelBlock A Q) X X' ∧ RelatedBy Q Y Y' := by
  obtain ⟨x,hx,hx₀,hx₁,hv⟩ := hx
  obtain ⟨y,hy,hy₀,hy₁,hw⟩ := hy
  let Q := v.comparison w e
  let a := fun l => adjoint B E g (lieKernelMapLinear B extK (x l))
  let b := fun l => lieKernelMapLinear B extK (y l)
  have hq := comparison_lie v w (g ≫ π.hom.hom) e he
  have h₀ (l : Fin k) : a (finSumFinEquiv (Sum.inl l)) = b (finSumFinEquiv (Sum.inl l)) := by
    simp only [a, b, hx₀, hy₀, ← lieKernelHomLinear_map, h.adjoint_kernel]
  have hz (t : Additive (lieKernel B E)) (ht' : targetMapLinear π E t = 0) :
      ∃ c : Fin k → E, ∑ l, c l • b (finSumFinEquiv (Sum.inl l)) = t := by
    simp only [b, hy₀]
    exact kernel_expansion h ht z t ht'
  have h₁ (l : Fin d) : targetMapLinear π E (a (finSumFinEquiv (Sum.inr l))) =
      ∑ s, Q s l • targetMapLinear π E (b (finSumFinEquiv (Sum.inr s))) := by
    simp only [a, b, lieKernelHomLinear_adjoint, lieKernelHomLinear_map, hx₁, hy₁]
    exact hq l
  obtain ⟨A,hA⟩ := exists_kernelBlock (targetMapLinear π E) a b Q h₀ hz h₁
  rw [funext hx, funext hy, funext hv, funext hw]
  exact ⟨A,Q,relatedBy_lie ρ x y g _ hA,relatedBy_lie τ _ _ (g ≫ π.hom.hom) Q hq⟩

end Langlands.Stabilization.TwistedElliptic.TraceDensity

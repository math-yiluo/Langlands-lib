import Langlands.Stabilization.TwistedElliptic.ProjectionIntertwining
import Langlands.Stabilization.TwistedElliptic.InnerLocalDescent
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport

/-! # Simultaneous tangent transport for a special projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeneralLinear.DualNumber TraceDensity GeometricTransport Centralizer

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {B H U : GroupScheme (Spec (CommRingCat.of F))}
  {n m : ℕ}

theorem GeometricTransport.transport_inclusion (e : overClosure B ≅ overClosure H)
    (k : U ⟶ B) (l : U ⟶ H)
    (he : (GroupScheme.baseChange (toAlgebraicClosure F)).map k ≫ e.hom =
      (GroupScheme.baseChange (toAlgebraicClosure F)).map l)
    (A : Type u) [CommRing A] [Algebra F A] [Algebra (AlgebraicClosure F) A]
    [IsScalarTower F (AlgebraicClosure F) A] (x : Lie.AffinePoints U A) :
    transport e A (U.affinePointsTarget k (CommAlgCat.of F A) x) =
      U.affinePointsTarget l (CommAlgCat.of F A) x := by
  obtain ⟨y, rfl⟩ := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) U A).surjective x
  rw [affinePointsTarget_apply, affinePointsTarget_apply,
    ← Lie.affineBaseChangeEquiv_target F (AlgebraicClosure F) k,
    ← Lie.affineBaseChangeEquiv_target F (AlgebraicClosure F) l]
  let r := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) B A
  let s := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H A
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  change s (r.symm (r (y ≫ (b.map k).hom.hom)) ≫ e.hom.hom.hom) = s (y ≫ (b.map l).hom.hom)
  rw [MulEquiv.symm_apply_apply, Category.assoc, ← Grp.comp_hom_hom]
  exact congrArg (fun i : overClosure U ⟶ overClosure H => s (y ≫ i.hom.hom)) he

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {f : Enlargement.InnerProjection Y Z}

namespace Enlargement.InnerProjection

theorem geometric_points (f : InnerProjection Y Z) (x : Geom Y.B) :
    geomIso Z.e (GaloisH1.onPoints f.hom x) = GaloisH1.onPoints f.base.hom (geomIso Y.e x) := by
  apply (geomEquiv Q.H).symm.injective
  have e {A C : GroupScheme (Spec (CommRingCat.of F))} (i : overClosure A ≅ overClosure C)
      (g : Geom A) : (geomEquiv C).symm (geomIso i g) =
        rationalPoints.map i.hom ((geomEquiv A).symm g) :=
    (geomEquiv C).symm_apply_apply _
  rw [e, geomEquiv_symm_onPoints,
    geomEquiv_symm_onPoints, e]
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  let g := (geomEquiv Y.B).symm x
  change (g ≫ (b.map f.hom).hom.hom) ≫ Z.e.hom.hom.hom =
    (g ≫ Y.e.hom.hom.hom) ≫ (b.map f.base.hom).hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
  exact congrArg (fun i : overClosure Y.B ⟶ overClosure Q.H => g ≫ i.hom.hom) f.geometric

namespace Comparison

theorem kernel_transport (c : f.Comparison y) (A : Type u) [CommRing A] [Algebra F A]
    [Algebra (AlgebraicClosure F) A] [IsScalarTower F (AlgebraicClosure F) A]
    (w : Lie.AffinePoints P.H A) (x : Lie.AffinePoints c.K.toGrp A) :
    w * transport Y.e A (GroupScheme.affinePointsTarget c.K.toGrp c.k (CommAlgCat.of F A) x) * w⁻¹ =
      GroupScheme.affinePointsTarget c.K.toGrp (c.l ≫ P.i) (CommAlgCat.of F A) x := by
  let t := transport Y.e A
  let a := GroupScheme.affinePointsTarget c.K.toGrp c.k (CommAlgCat.of F A) x
  have hc : Commute a (t.symm w) :=
    commute_of_mem_center (c.ambient.2.1 _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)) _
  have he : Commute (t a) w := by simpa using hc.map t
  rw [← he.eq, mul_inv_cancel_right]
  exact transport_inclusion Y.e c.k _ c.compatible A x

end Comparison
end Enlargement.InnerProjection

variable {V E : Type u} [CommRing V] [Field E] [Algebra F V] [Algebra F E]
  [Algebra V E] [IsScalarTower F V E] [Algebra (AlgebraicClosure F) E]
  [IsScalarTower F (AlgebraicClosure F) E]
  {J : GroupScheme (Spec (CommRingCat.of V))} [IsAffineHom J.X.hom] [IsAffineHom P.I.X.hom]
  {j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F V)).obj Y.B}

/-- The Lie equivalence and a single conjugator on dual numbers from recovery
of the local model over a comparison field. -/
structure Enlargement.Inner.TangentRecovery (Y : P.Inner D)
    (j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F V)).obj Y.B)
    (E : Type u) [Field E] [Algebra F E] [Algebra V E] [IsScalarTower F V E]
    [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E] where
  equiv : Additive (lieKernel J E) ≃ₗ[E] Additive (lieKernel P.I E)
  w : Lie.AffinePoints P.H (DualNumber E)
  compare : ∀ X : Additive (lieKernel J E),
    w * transport Y.e (DualNumber E) (ambientPoint j (DualNumber E) X.toMul.val) * w⁻¹ =
      P.I.affinePointsTarget P.i (CommAlgCat.of F (DualNumber E)) (equiv X).toMul.val

namespace Enlargement.InnerProjection.Comparison

variable {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
  {ρ' : MatrixRepresentation Z.B (Fin m)} {τ' : MatrixRepresentation Q.H (Fin m)}

local notation "A" => CommAlgCat.of F (DualNumber E)

theorem source_and_kernel (c : f.Comparison y) (v : Y.TangentRecovery j E) (h : Y.Matched ρ τ) :
    ∃ C : (Matrix (Fin n) (Fin n) E)ˣ,
      (∀ X : lieKernel J E, C.val * ((ρ.pullAlong (algebraBaseMap F V)).restrict j).tangentMatrix E X *
        (C⁻¹).val = (τ.restrict P.i).tangentMatrix E (v.equiv (Additive.ofMul X)).toMul) ∧
      (∀ X : lieKernel c.K.toGrp E, C.val * (ρ.restrict c.k).tangentMatrix E X * (C⁻¹).val =
        ((τ.restrict P.i).restrict c.l).tangentMatrix E X) := by
  obtain ⟨_, _, W, hW⟩ := h
  obtain ⟨L, hL⟩ := intertwine_algebra Y.reductive Y.e ρ τ W hW (DualNumber E)
  let T := τ.affineMatrix A v.w * L
  have ht (x : Lie.AffinePoints Y.B (DualNumber E)) (z : Lie.AffinePoints P.H (DualNumber E))
      (hx : v.w * transport Y.e (DualNumber E) x * v.w⁻¹ = z) :
      T * ρ.affineMatrix A x * T⁻¹ = τ.affineMatrix A z := by
    rw [← hx, map_mul, map_mul, map_inv, ← hL]
    simp only [T, mul_inv_rev, mul_assoc]
  refine ⟨matrixReduction (Fin n) E T, fun X => ?_, fun X => ?_⟩
  · have hx := ht _ _ (v.compare (Additive.ofMul X))
    rw [ambientPoint_matrix, affinePointsTarget_apply, ← MatrixRepresentation.affineMatrix_restrict,
      MatrixRepresentation.affineMatrix_lieKernel, MatrixRepresentation.affineMatrix_lieKernel,
      conjugate_matrixUnit] at hx
    have he := congrArg coefficients hx
    rw [coefficients_matrixUnit, coefficients_matrixUnit] at he
    exact he
  · have hx := ht _ _ (c.kernel_transport (DualNumber E) v.w X.val)
    rw [affinePointsTarget_apply, affinePointsTarget_apply, ← MatrixRepresentation.affineMatrix_restrict,
      ← MatrixRepresentation.affineMatrix_restrict, ← MatrixRepresentation.restrict_comp,
      MatrixRepresentation.affineMatrix_lieKernel, MatrixRepresentation.affineMatrix_lieKernel,
      conjugate_matrixUnit] at hx
    simpa only [coefficients_matrixUnit] using congrArg coefficients hx

theorem pulled_transport (c : f.Comparison y) (v : Y.TangentRecovery j E) (h : Z.Matched ρ' τ') :
    ∃ C : (Matrix (Fin m) (Fin m) E)ˣ, ∀ X : lieKernel J E,
      C.val * (((ρ'.restrict f.hom).pullAlong (algebraBaseMap F V)).restrict j).tangentMatrix E X *
        (C⁻¹).val = ((τ'.restrict c.j).restrict c.π).tangentMatrix E (v.equiv (Additive.ofMul X)).toMul := by
  obtain ⟨_, _, W, hW⟩ := h
  have hw (x : Geom Y.B) :
      W * (ρ'.restrict f.hom).affineMatrix (CommAlgCat.of F (AlgebraicClosure F)) x * W⁻¹ =
      (τ'.restrict f.base.hom).affineMatrix (CommAlgCat.of F (AlgebraicClosure F)) (geomIso Y.e x) := by
    rw [MatrixRepresentation.affineMatrix_restrict, MatrixRepresentation.affineMatrix_restrict]
    have hx := hW (GaloisH1.onPoints f.hom x)
    rw [f.geometric_points] at hx
    exact hx
  obtain ⟨C, hC⟩ := intertwine_tangent Y.reductive Y.e _ _ W hw j P.i v.w
  refine ⟨C, fun X => ?_⟩
  rw [MatrixRepresentation.restrict_comp, c.square, ← MatrixRepresentation.restrict_comp]
  exact hC X _ (v.compare (Additive.ofMul X))

variable {K : Type u} [NontriviallyNormedField K] [Algebra F K] [Algebra K E]
  [IsScalarTower F K E] {J₀ : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J₀.X.hom]
  [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.I).X.hom]
  {j₀ : J₀ ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj Y.B}

theorem intertwining (c : f.Comparison y) [IsAffineHom c.K.toGrp.X.hom]
    (v : Y.TangentRecovery j₀ E) (h : Y.Matched ρ τ) (h' : Z.Matched ρ' τ') :
    Nonempty (ProjectionIntertwining E ((ρ.pullAlong (algebraBaseMap F K)).restrict j₀)
      ((τ.restrict P.i).pullAlong (algebraBaseMap F K))
      (((ρ'.restrict f.hom).pullAlong (algebraBaseMap F K)).restrict j₀)
      (((τ'.restrict c.j).restrict c.π).pullAlong (algebraBaseMap F K))
      (ρ.restrict c.k) ((τ.restrict P.i).restrict c.l)) := by
  obtain ⟨C, hC, hk⟩ := c.source_and_kernel v h
  obtain ⟨W, hW⟩ := c.pulled_transport v h'
  let u := Lie.kernelBaseChangeLinearEquiv F K P.I E
  refine ⟨v.equiv.trans u.symm, C, W, fun X => ?_, fun X => ?_, fun X => hk X.toMul⟩
  · rw [MatrixRepresentation.kernelDifferential_pullAlong]
    exact (hC X.toMul).trans (congrArg ((τ.restrict P.i).kernelDifferential E)
      (u.apply_symm_apply (v.equiv X)).symm)
  · rw [MatrixRepresentation.kernelDifferential_pullAlong]
    exact (hW X.toMul).trans (congrArg (((τ'.restrict c.j).restrict c.π).kernelDifferential E)
      (u.apply_symm_apply (v.equiv X)).symm)

end Enlargement.InnerProjection.Comparison
end Langlands.Stabilization.TwistedElliptic

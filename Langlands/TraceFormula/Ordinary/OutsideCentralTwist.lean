import Langlands.TraceFormula.Ordinary.OutsideInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Central unitary twists of the outside Frobenius classes -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

private theorem semisimple_of_left_inverse_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (A : Module.End ℂ E)
    (h : A.adjoint * A = 1) : A.IsSemisimple := by
  have hid (x : E) : A.adjoint (A x) = x := DFunLike.congr_fun h x
  have hinj : Function.Injective A := Function.LeftInverse.injective hid
  apply Module.End.isSemisimple_iff.mpr
  intro p hp
  have hs : Function.Surjective (A.restrict hp) := LinearMap.surjective_of_injective fun x y e =>
    Subtype.ext (hinj (congrArg Subtype.val e))
  refine ⟨pᗮ, ?_, Submodule.isCompl_orthogonal p⟩
  rw [A.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  refine (p.mem_orthogonal _).mpr fun y hy => ?_
  obtain ⟨z, hz⟩ := hs ⟨y, hy⟩
  have he : A z = y := congrArg Subtype.val hz
  rw [← he, ← LinearMap.adjoint_inner_right, hid]
  exact (p.mem_orthogonal _).mp hx _ z.property

theorem semisimple_unitary {n : ℕ} (z : ComplexGL n) (h : star z = z⁻¹) :
    Module.End.IsSemisimple z.val.toLin' := by
  refine (LinearEquiv.isSemisimple_iff z.val.toLin' z.val.toEuclideanLin
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm rfl).mpr ?_
  apply semisimple_of_left_inverse_adjoint
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change Matrix.toLpLinAlgEquiv 2 (star z.val) * Matrix.toLpLinAlgEquiv 2 z.val = 1
  rw [← map_mul, ← Units.coe_star, h, Units.inv_mul, map_one]

variable {M : TwistedMatrixLGroup UnramifiedWeil}

theorem twist_commutes (z : twistFixed M) {g : ComplexGL M.n} {w : UnramifiedWeil}
    (hg : (g,w) ∈ M.group) : g * z.val = z.val * g :=
  congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp z.property.1.2 (g,w) hg)

/-- Multiply the semisimple lift by a unitary element of the fixed centre. -/
def twistLift (z : twistFixed M) (h : star z.val = z.val⁻¹)
    (x : FrobeniusLift M.toMatrixLGroup) : FrobeniusLift M.toMatrixLGroup := by
  refine ⟨x.val * z.val, ?_, ?_⟩
  · have hz : (z.val, (1 : UnramifiedWeil)) ∈ M.group := z.property.1.1
    simpa using M.group.mul_mem x.property.1 hz
  · have hc : Commute x.val.val z.val.val := congrArg Units.val (twist_commutes z x.property.1)
    rw [Units.val_mul, Matrix.toLin'_mul]
    exact Module.End.IsSemisimple.mul_of_commute (hc.map Matrix.toLinAlgEquiv')
      x.property.2 (semisimple_unitary z.val h)

/-- The resulting class is independent of the Frobenius lift. -/
def twistClass (z : twistFixed M) (h : star z.val = z.val⁻¹) :
    FrobeniusClass M.toMatrixLGroup → FrobeniusClass M.toMatrixLGroup :=
  Quotient.map (twistLift z h) (by
    rintro x y ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change u.val * (x.val * z.val) = y.val * z.val * u.val
    rw [← mul_assoc, hu, mul_assoc, twist_commutes z (w := 1) u.property, mul_assoc])

theorem unitary_twistLift (z : twistFixed M) (h : star z.val = z.val⁻¹)
    (x : FrobeniusLift M.toMatrixLGroup) (hu : Adjoint.UnitaryClass M x.val) :
    Adjoint.UnitaryClass M (twistLift z h x).val := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, ?_⟩
  change u.val * (star (x.val * z.val))⁻¹ = x.val * z.val * u.val
  rw [star_mul, h, mul_inv_rev, inv_inv, ← mul_assoc, hu, mul_assoc,
    twist_commutes z (w := 1) u.property, mul_assoc]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)}
  (p : U.Family V) (z : ∀ v : Outside V, twistFixed (U.L v.val))
  (h : ∀ v, star (z v).val = (z v).val⁻¹)

def twistFamily : U.Family V where
  good := p.good
  value v hv := twistClass (z ⟨v,hv⟩) (h _) (p.value v hv)

theorem unitary_twistFamily (hu : Unitary p) : Unitary (twistFamily p z h) := by
  intro v hv
  obtain ⟨x, hx, hx'⟩ := hu v hv
  refine ⟨twistLift (z ⟨v,hv⟩) (h _) x, ?_, unitary_twistLift _ _ x hx'⟩
  exact congrArg (twistClass (z ⟨v,hv⟩) (h _)) hx

theorem twistFamily_restrict {T : Finset (FinitePlace F)} (i : V ⊆ T) :
    (twistFamily p z h).restrict i = twistFamily (p.restrict i)
      (fun v => z ⟨v.val, fun hv => v.property (i hv)⟩) (fun _ => h _) := rfl

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

import Langlands.Stabilization.TwistedElliptic.CoefficientConversion
import Mathlib.LinearAlgebra.Contraction

/-! # Integral pairings and split coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Endoscopy Endoscopy.Data Endoscopy.Parameter
  Endoscopy.Generic Coefficient Representation

universe u

set_option autoImplicit false

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {C : GlobalData F U}

/-- The rational characters identify with the invariant integral functionals on the
character module of the dual centre. The pullbacks on the two sides are adjoint. -/
structure RationalPairing (θ : G ≅ G) (C : GlobalData F U) where
  pair : rationalCharacters G →ₗ[ℤ] Module.Dual ℤ C.G.M
  injective : Function.Injective pair
  invariant : ∀ f, f ∈ pair.range ↔ ∀ σ x, f (C.G.ρ σ x) = f x
  adjoint : ∀ χ x, pair (characterRestrict θ.hom χ) x = pair χ (C.pull x)

namespace RationalPairing

variable (P : RationalPairing θ C)

theorem split_surjective (C : GlobalData F U) : Function.Surjective C.G.splitMap :=
  (Submodule.torsion ℤ (Coinvariants C.G.ρ)).mkQ_surjective.comp (Coinvariants.mk_surjective C.G.ρ)

private theorem torsion_le_ker {X : Type} [AddCommGroup X] (f : X →ₗ[ℤ] ℤ) :
    Submodule.torsion ℤ X ≤ f.ker := by
  intro x hx
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  have h := congrArg f ha
  rw [map_zero, Submonoid.smul_def, map_smul, smul_eq_mul] at h
  exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp h).resolve_left (nonZeroDivisors.coe_ne_zero a))

/-- Descent through the coinvariants and their torsion. -/
def descend (χ : rationalCharacters G) : Module.Dual ℤ C.G.splitLattice :=
  let l := Coinvariants.lift C.G.ρ (P.pair χ) (fun σ => LinearMap.ext fun x =>
    (P.invariant _).mp ⟨χ,rfl⟩ σ x)
  (Submodule.torsion ℤ (Coinvariants C.G.ρ)).liftQ l (torsion_le_ker l)

theorem descend_split (χ : rationalCharacters G) (x : C.G.M) :
    P.descend χ (C.G.splitMap x) = P.pair χ x := rfl

private def desc : rationalCharacters G →ₗ[ℤ] Module.Dual ℤ C.G.splitLattice where
  toFun := P.descend
  map_add' χ ψ := by
    apply LinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := split_surjective C a
    rw [LinearMap.add_apply, descend_split, descend_split, descend_split, map_add,
      LinearMap.add_apply]
  map_smul' n χ := by
    apply LinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := split_surjective C a
    rw [RingHom.id_apply, LinearMap.smul_apply, descend_split, descend_split, map_smul,
      LinearMap.smul_apply]

private theorem bijective : Function.Bijective P.desc := by
  constructor
  · intro χ ψ he
    apply P.injective
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun he (C.G.splitMap x)
  · intro f
    have h : f.comp C.G.splitMap ∈ P.pair.range := by
      apply (P.invariant _).mpr
      intro σ x
      exact congrArg (fun z => f ((Submodule.torsion ℤ (Coinvariants C.G.ρ)).mkQ z))
        (Coinvariants.mk_self_apply C.G.ρ σ x)
    obtain ⟨χ,hχ⟩ := h
    refine ⟨χ, LinearMap.ext fun a => ?_⟩
    obtain ⟨x,rfl⟩ := split_surjective C a
    exact DFunLike.congr_fun hχ x

/-- The descended pairing is perfect over the integers. -/
def lattice : rationalCharacters G ≃ₗ[ℤ] Module.Dual ℤ C.G.splitLattice :=
  LinearEquiv.ofBijective P.desc P.bijective

theorem lattice_split (χ : rationalCharacters G) (x : C.G.M) :
    P.lattice χ (C.G.splitMap x) = P.pair χ x := rfl

theorem lattice_adjoint (χ : rationalCharacters G) (x : C.G.splitLattice) :
    P.lattice (characterRestrict θ.hom χ) x = P.lattice χ (C.θ x) := by
  obtain ⟨y,rfl⟩ := split_surjective C x
  rw [C.descends, lattice_split, lattice_split, P.adjoint]

section Extension

variable {A X : Type} [AddCommGroup A] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (e : A ≃ₗ[ℤ] Module.Dual ℤ X)

private def evalInt : (ℝ ⊗[ℤ] X) ≃ₗ[ℤ] (A →ₗ[ℤ] ℝ) := by
  let : Module.Free ℤ A := Module.Free.of_equiv e.symm
  let : Module.Finite ℤ A := Module.Finite.equiv e.symm
  exact (TensorProduct.comm ℤ ℝ X).trans
    ((TensorProduct.congr ((Module.evalEquiv ℤ X).trans e.dualMap) (LinearEquiv.refl ℤ ℝ)).trans
      (dualTensorHomEquiv ℤ A ℝ))

private theorem evalInt_tmul (r : ℝ) (x : X) (χ : A) :
    evalInt e (r ⊗ₜ[ℤ] x) χ = e χ x • r := rfl

/-- Real extension of the pairing, with the tensor factor on the left. -/
def evalReal : (ℝ ⊗[ℤ] X) ≃ₗ[ℝ] (A →+ ℝ) := by
  refine (show (ℝ ⊗[ℤ] X) ≃ₗ[ℝ] (A →ₗ[ℤ] ℝ) from ?_).trans (addMonoidHomLequivInt ℝ).symm
  refine { (evalInt e).toAddEquiv with map_smul' := ?_ }
  intro r a
  change evalInt e (r • a) = r • evalInt e a
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul s x =>
    apply LinearMap.ext
    intro χ
    rw [TensorProduct.smul_tmul', evalInt_tmul, LinearMap.smul_apply, evalInt_tmul,
      smul_comm]

theorem evalReal_tmul (r : ℝ) (x : X) (χ : A) :
    evalReal e (r ⊗ₜ[ℤ] x) χ = e χ x • r := rfl

end Extension

private theorem free_finite (X : Type) [AddCommGroup X] [Module.Finite ℤ X] :
    Module.Free ℤ (X ⧸ Submodule.torsion ℤ X) ∧
    Module.Finite ℤ (X ⧸ Submodule.torsion ℤ X) := ⟨inferInstance, inferInstance⟩

/-- Evaluation on rational characters in the real split space. -/
def evaluate : (ℝ ⊗[ℤ] C.G.splitLattice) ≃ₗ[ℝ] RealCharacterDual F G := by
  have h := @free_finite _ _ (Coinvariants.instFinite C.G.ρ)
  exact @evalReal _ _ _ _ h.1 h.2 P.lattice

theorem evaluate_tmul (r : ℝ) (x : C.G.splitLattice) (χ : rationalCharacters G) :
    P.evaluate (r ⊗ₜ[ℤ] x) χ = P.lattice χ x • r := rfl

theorem equivariant (a : ℝ ⊗[ℤ] C.G.splitLattice) :
    realCharacterDualMap F G G θ.hom (P.evaluate a) =
      P.evaluate (C.θ.toLinearMap.baseChange ℝ a) := by
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul r x =>
    apply AddMonoidHom.ext
    intro χ
    rw [LinearMap.baseChange_tmul]
    change P.evaluate (r ⊗ₜ[ℤ] x) (characterRestrict θ.hom χ) = P.evaluate (r ⊗ₜ[ℤ] C.θ x) χ
    rw [evaluate_tmul, evaluate_tmul, P.lattice_adjoint]

/-- Split coordinates from the integral action on the two character modules. -/
def coordinates : SplitCoordinates θ C where
  e := P.evaluate.symm
  intertwines := by
    intro x
    obtain ⟨a,rfl⟩ := P.evaluate.surjective x
    rw [splitDifference, LinearMap.sub_apply, LinearMap.id_apply, P.equivariant,
      map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.sub_apply,
      neg_sub]
    rfl

end RationalPairing

end Langlands.Stabilization.TwistedElliptic

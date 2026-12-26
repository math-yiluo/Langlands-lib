import Mathlib.RingTheory.TensorProduct.Finite
import Langlands.Stabilization.Coefficient.ComparisonProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasure

/-! # Split coordinates and comparison of elliptic coefficients -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Endoscopy Endoscopy.Data Endoscopy.Parameter
  Endoscopy.Generic Coefficient

universe u

set_option autoImplicit false

namespace CoefficientConversion

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]

/-- An operator on the quotient by its kernel. -/
def moving (f : Module.End ℝ V) : Module.End ℝ (V ⧸ f.ker) :=
  f.ker.mapQ f.ker f (by
    intro x hx
    change f (f x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero])

/-- Intertwining up to sign carries the entire fixed space onto the fixed space. -/
theorem map_ker (f : Module.End ℝ V) (g : Module.End ℝ X) (e : V ≃ₗ[ℝ] X)
    (he : ∀ x, e (f x) = -g (e x)) : f.ker.map e.toLinearMap = g.ker := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [LinearMap.mem_ker, ← neg_eq_zero, ← he, map_eq_zero_iff e e.injective]
  constructor
  · rintro ⟨z,hz,hzy⟩
    have h : z = y := e.injective hzy
    exact h ▸ LinearMap.mem_ker.mp hz
  · intro hy
    exact ⟨y, LinearMap.mem_ker.mpr hy, rfl⟩

/-- The induced change of coordinates on the moving quotient. -/
def movingEquiv (f : Module.End ℝ V) (g : Module.End ℝ X) (e : V ≃ₗ[ℝ] X)
    (he : ∀ x, e (f x) = -g (e x)) : (V ⧸ f.ker) ≃ₗ[ℝ] (X ⧸ g.ker) :=
  Submodule.Quotient.equiv f.ker g.ker e (map_ker f g e he)

theorem movingEquiv_apply (f : Module.End ℝ V) (g : Module.End ℝ X) (e : V ≃ₗ[ℝ] X)
    (he : ∀ x, e (f x) = -g (e x)) (v : V ⧸ f.ker) :
    movingEquiv f g e he (moving f v) = -(moving g (movingEquiv f g e he v)) := by
  obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective v
  change g.ker.mkQ (e (f x)) = -(g.ker.mkQ (g (e x)))
  rw [he, map_neg]

/-- The sign disappears in the absolute determinant on the moving quotient. -/
theorem abs_det (f : Module.End ℝ V) (g : Module.End ℝ X) (e : V ≃ₗ[ℝ] X)
    (he : ∀ x, e (f x) = -g (e x)) :
    |LinearMap.det (moving f)| = |LinearMap.det (moving g)| := by
  let q := movingEquiv f g e he
  have h : q.toLinearMap ∘ₗ moving f ∘ₗ q.symm.toLinearMap = (-1 : ℝ) • moving g := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := q.surjective z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.smul_apply, neg_one_smul]
    exact movingEquiv_apply f g e he x
  rw [← LinearMap.det_conj (moving f) q, h, LinearMap.det_smul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]

end CoefficientConversion

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- Coordinates for the real split centre and compatibility with the twisting operator. -/
structure SplitCoordinates (θ : G ≅ G) (C : GlobalData F U) where
  e : RealCharacterDual F G ≃ₗ[ℝ] ℝ ⊗[ℤ] C.G.splitLattice
  intertwines : ∀ x, e (splitDifference θ x) = -((1 - C.θ.toLinearMap).baseChange ℝ (e x))

namespace SplitCoordinates

variable {C : GlobalData F U} (s : SplitCoordinates θ C)

/-- From the logarithmic quotient in Labesse V.1 to the moving real space in MW VI. -/
def quotient : (RealCharacterDual F G ⧸ fixedSpace θ) ≃ₗ[ℝ]
    ((ℝ ⊗[ℤ] C.G.splitLattice) ⧸ LinearMap.ker ((1 - C.θ.toLinearMap).baseChange ℝ)) :=
  CoefficientConversion.movingEquiv _ _ s.e s.intertwines

theorem quotient_apply (x : RealCharacterDual F G ⧸ fixedSpace θ) :
    s.quotient (quotientDifference θ x) =
      -(CoefficientConversion.moving ((1 - C.θ.toLinearMap).baseChange ℝ) (s.quotient x)) :=
  CoefficientConversion.movingEquiv_apply _ _ s.e s.intertwines x

include s in
theorem jacobian_eq : jacobian θ = (j C : ℝ) := by
  obtain ⟨_, _, _, _, hcast, _⟩ := arthurDeterminant C
  rw [hcast]
  exact CoefficientConversion.abs_det (splitDifference θ) ((1 - C.θ.toLinearMap).baseChange ℝ)
    s.e s.intertwines

include s in
theorem positive : 0 < jacobian θ := by
  rw [s.jacobian_eq]
  exact_mod_cast (arthurDeterminant C).2.2.1

include s in
theorem regular : SplitRegular θ := by
  have aux (X : Type) [AddCommGroup X] [Module.Finite ℤ X] :
      Module.Finite ℝ (ℝ ⊗[ℤ] (X ⧸ Submodule.torsion ℤ X)) := inferInstance
  let : Module.Finite ℝ (ℝ ⊗[ℤ] C.G.splitLattice) :=
    @aux _ _ (Representation.Coinvariants.instFinite C.G.ρ)
  let : Module.Finite ℝ (RealCharacterDual F G) := Module.Finite.equiv s.e.symm
  exact (LinearMap.isUnit_iff_isUnit_det (quotientDifference θ)).mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp s.positive))

end SplitCoordinates

namespace CoefficientConversion

private theorem scale_iff (J a d o c t q p : ℝ) (ha : 0 < a) (hd : 0 < d) (ho : 0 < o)
    (hc : 0 < c) (ht : 0 < t) (hq : 0 < q) :
    J * a / d / (o * c * t) = a * q⁻¹ * p * o⁻¹ * t⁻¹ ↔ J * q = d * c * p := by
  field_simp

variable {L : QuasiSplitChart F} {A : EllipticEndoscopy L} {D : TwistedInnerForm θ L}
  {ha : EndoscopicAutomorphismStatement.{0}} (m : A.Measures D ha) {hG : IsConnectedReductive G}
  (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (C : GlobalData F U)

/-- Identifications of the two connected Tamagawa numbers and the outer automorphism order. -/
structure Invariants : Prop where
  ambient : M.ambientTau = (C.G.tau : ℝ)
  endoscopic : m.tau = (C.H.tau : ℝ)
  outer : A.outerIndex = Nat.card U.Out

/-- The remaining index comparison, involving the actual scalar of the split Haar measures. -/
def IndexEquality : Prop :=
  jacobian θ * componentOrder (centralQuotient U) =
    (N.index : ℝ) * (m.ratio M : ℝ) * componentOrder (overlap U)

variable {m M N C}

theorem ks_iff (h : Invariants m M C) (hB : B.toMatrixLGroup.IsReductiveModel)
    (hU : HasDiagonalCartan U.dual) (hd : 0 < N.index) (hc : 0 < m.ratio M) :
    m.coefficient M N = (ksCoefficient C : ℝ) ↔ IndexEquality (U := U) m M N := by
  obtain ⟨_,_,_,_,_,_,_,_,hq,_,_,hfin⟩ := automorphismIndices C hB hU
  have ho : 0 < Nat.card U.Out := Nat.card_pos
  rw [EllipticEndoscopy.Measures.coefficient, EllipticMeasures.twistedTau, ksCoefficient,
    ksAmbient, h.outer, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_inv, Rat.cast_inv, Rat.cast_inv, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_natCast, ← h.ambient, ← h.endoscopic]
  exact scale_iff _ _ _ _ _ _ _ _ M.ambient_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr ho)
    hc m.tau_pos (Nat.cast_pos.mpr hq)

theorem ks_eq_jacobian_mul_mw (s : SplitCoordinates θ C)
    (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual) :
    (ksCoefficient C : ℝ) = jacobian θ * (mwCoefficient C : ℝ) := by
  obtain ⟨_,_,_,_,_,hk,_⟩ := mwArthurCoefficient C hB hU
  rw [hk, Rat.cast_mul, s.jacobian_eq]

theorem mw_iff (s : SplitCoordinates θ C) (h : Invariants m M C)
    (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)
    (hd : 0 < N.index) (hc : 0 < m.ratio M) :
    m.coefficient M N / jacobian θ = (mwCoefficient C : ℝ) ↔ IndexEquality (U := U) m M N := by
  rw [div_eq_iff s.positive.ne', mul_comm, ← ks_eq_jacobian_mul_mw s hB hU,
    ks_iff h hB hU hd hc]

theorem raw_eq_iff (s : SplitCoordinates θ C) (h : Invariants m M C)
    (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)
    (hd : 0 < N.index) (hc : 0 < m.ratio M) (hi : IndexEquality (U := U) m M N) :
    m.coefficient M N = (mwCoefficient C : ℝ) ↔ jacobian θ = 1 := by
  have hp : 0 < (mwCoefficient C : ℝ) := by
    exact_mod_cast (mwArthurCoefficient C hB hU).2.1
  rw [(ks_iff h hB hU hd hc).mpr hi, ks_eq_jacobian_mul_mw s hB hU]
  exact mul_eq_right₀ hp.ne'

end CoefficientConversion

end Langlands.Stabilization.TwistedElliptic

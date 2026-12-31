import Langlands.TraceFormula.Local.RaoLieStructureStatement
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity
import Langlands.Algebra.ReductiveCenterDerived
import Langlands.Algebra.JacobsonMorozov

/-! # A rational invariant form and triples for nilpotent Lie elements -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry LieAlgebra Module
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme GroupScheme.Lie Endoscopy.Weighted Langlands.Algebra
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

universe u
namespace RaoLie

attribute [local instance 100] LieRing.ofAssociativeRing

section Form
variable {k L idx : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [HasCentralRadical k L] [Fintype idx]

local notation "Z" => (LieAlgebra.center k L : Submodule k L)
local notation "P" => centerDerivedProjection (k := k) (L := L)
local notation "K" => killingForm k L

theorem exists_form (c : Module.Basis idx k Z) :
    ∃ β : LinearMap.BilinForm k L, β.IsSymm ∧ β.Nondegenerate ∧ β.lieInvariant L ∧
      ∀ e : L ≃ₗ⁅k⁆ L, (∀ z ∈ Z, e z = z) → ∀ x y, β (e x) (e y) = β x y := by
  let β : LinearMap.BilinForm k L :=
    K + ∑ j : idx, (LinearMap.mul k k).compl₁₂ ((c.coord j).comp P) ((c.coord j).comp P)
  have hβ (x y : L) : β x y = K x y + ∑ j, c.repr (P x) j * c.repr (P y) j := by
    simp [β, LinearMap.add_apply, LinearMap.sum_apply]
    rfl
  have hs : β.IsSymm := by
    constructor
    intro x y
    simp only [hβ]
    congr 1
    · exact LieModule.traceForm_comm k L L x y
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hleft (x : L) (hx : ∀ y, β x y = 0) : x = 0 := by
    have hPx : P x = 0 := by
      apply c.repr.injective
      ext i
      have hz : (c i : L) ∈ (K).orthogonal ⊤ := by
        rw [killingOrthogonal_top_eq_center]
        exact (c i).property
      have hK : K x (c i) = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp hz x Submodule.mem_top
      have h := hx (c i)
      rw [hβ, hK, zero_add, centerDerivedProjection_apply_center, c.repr_self] at h
      rw [map_zero]
      simpa [Finsupp.single_apply] using h
    have ho : x ∈ (K).orthogonal ⊤ := by
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro y _
      rw [LieModule.traceForm_comm k L L y x]
      have h := hx y
      rw [hβ, hPx, map_zero] at h
      simpa using h
    rw [killingOrthogonal_top_eq_center] at ho
    have hproj := centerDerivedProjection_apply_center (k := k) ⟨x, ho⟩
    rw [hPx] at hproj
    exact congrArg Subtype.val hproj.symm
  refine ⟨β, hs, ⟨hleft, fun x hx => hleft x fun y => (hs.eq x y).trans (hx y)⟩, ?_, ?_⟩
  · have hP (x y : L) : P ⁅x, y⁆ = 0 :=
      (centerDerivedProjection_apply_eq_zero_iff _).mpr
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
    intro x y z
    rw [hβ, hβ, hP, hP, map_zero]
    simpa using (LieModule.traceForm_lieInvariant k L L x y z)
  · intro e he x y
    simp only [hβ, LieAlgebra.killingForm_of_equiv_apply,
      centerDerivedProjection_apply_equiv e he]

end Form

section Triple
variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [HasCentralRadical k L]

theorem derived_triple (d : L) (hd : d ∈ derivedSeries k L 1)
    (h : IsNilpotent (LieAlgebra.ad k L d)) (hne : d ≠ 0) :
    ∃ H Y : L, IsSl2Triple H d Y := by
  let D := derivedSeries k L 1
  have : IsKilling k D :=
    isKilling_derived_of_radical_eq_center HasCentralRadical.radical_eq_center
  let e : D := ⟨d, hd⟩
  have he : e ≠ 0 := fun he => hne (congrArg Subtype.val he)
  have hn : IsNilpotent (LieAlgebra.ad k D e) :=
    (D : LieSubalgebra k L).isNilpotent_ad_of_isNilpotent_ad (x := e) h
  obtain ⟨H, Y, ht⟩ := jacobsonMorozov (k := k) e he hn
  exact ⟨H, Y, fun hh => ht.h_ne_zero (Subtype.ext hh),
    congrArg Subtype.val ht.lie_e_f, congrArg Subtype.val ht.lie_h_e_nsmul,
    congrArg Subtype.val ht.lie_h_f_nsmul⟩

/-- An endomorphism of weight two is nilpotent, since its nonzero powers
have distinct weights in a finite-dimensional space. -/
theorem nilpotent_of_weight_two {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (a b : Module.End k V) (h : ⁅a, b⁆ = 2 • b) :
    IsNilpotent b := by
  have hp (n : ℕ) : ⁅a, b ^ n⁆ = ((n : k) * 2) • b ^ n := by
    induction n with
    | zero => simp [LieRing.of_associative_ring_bracket]
    | succ n ih =>
      have hmul : ⁅a, b ^ n * b⁆ = ⁅a, b ^ n⁆ * b + b ^ n * ⁅a, b⁆ := by
        simp only [LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc]
        abel
      rw [pow_succ, hmul, ih, h, smul_mul_assoc, mul_smul_comm,
        Nat.cast_succ, add_mul, one_mul, add_smul, two_smul, two_smul]
  by_contra hn
  have hf : Function.Injective (fun n : ℕ => (n : k) * 2) := by
    intro m n hmn
    exact Nat.cast_injective (R := k) (mul_right_cancel₀ (by norm_num : (2 : k) ≠ 0) hmn)
  apply Set.infinite_range_of_injective hf
  apply (LieAlgebra.ad k (Module.End k V) a).finite_hasEigenvalue.subset
  rintro _ ⟨n, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := b ^ n)
    ⟨Module.End.mem_eigenspace_iff.mpr (hp n), fun hz => hn ⟨n, hz⟩⟩

end Triple

section Group
variable {k : Type u} [Field k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [Smooth G.X.hom] [ConnectedSpace G.X.left]

set_option maxHeartbeats 1000000 in
theorem smul_center (g : rationalPoints G) (x : RationalLie.Space G)
    (hx : x ∈ LieAlgebra.center k (RationalLie.Space G)) : g • x = x := by
  let c := finiteCoordinates G
  have hLie : elementCentralizerLie G x.toMul = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    apply (mem_elementCentralizerLie_iff_adjointDifferential c x.toMul y.toMul).2
    change adjointDifferentialLieHom c y (c.equiv (.of (CommRingCat.of k) k) x) = 0
    rw [adjointDifferentialLieHom_apply_bracket, hx y, map_zero]
  obtain ⟨H, j, hj, hclosed⟩ := elementCentralizer_isClosedRepresentable G x.toMul
  let : IsClosedImmersion j.hom.hom.left := hclosed
  have hA : IsAffineHom H.X.hom := by rw [← j.hom.hom.w]; infer_instance
  have hft : LocallyOfFiniteType H.X.hom := by rw [← j.hom.hom.w]; infer_instance
  have hfull : elementCentralizer G x.toMul = ⊤ :=
    RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top j hj hclosed
      (affineCartierSmooth k H hA hft) hLie
  have h := (mem_elementCentralizer_adjoint_iff G x.toMul (AffineWeil.sectionsCoeffEquiv k G g)).mp
    (by rw [hfull]; trivial)
  rw [TorusConjugation.lieKernelMapLinear_ofId_self] at h
  exact h

omit [CharZero k] [ConnectedSpace G.X.left] in
theorem nilpotent_ad {d : ℕ} (c : FiniteCoordinates G d) (X : RationalLie.Space G)
    (hX : IsNilpotent ((adjointRepresentation c).kernelDifferential k X)) :
    IsNilpotent (LieAlgebra.ad k (RationalLie.Space G) X) := by
  let e : RationalLie.Space G ≃ₗ[k] (Fin d → k) :=
    c.equiv (CommAlgCat.of (CommRingCat.of k) k)
  let E := e.conjAlgEquiv k
  let M : Matrix (Fin d) (Fin d) k ≃ₐ[k] Module.End k (Fin d → k) := Matrix.toLinAlgEquiv'
  have hconj : E (LieAlgebra.ad k (RationalLie.Space G) X) =
      M ((adjointRepresentation c).kernelDifferential k X) := by
    apply LinearMap.ext
    intro v
    obtain ⟨Y, rfl⟩ := e.surjective v
    rw [LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
    exact (adjointDifferentialLieHom_apply_bracket c X Y).symm
  apply (IsNilpotent.map_iff E.injective).mp
  rw [hconj]
  exact hX.map M

set_option maxHeartbeats 1000000 in
theorem center_component_zero (hrad : HasTrivialUnipotentRadical G)
    (z d : RationalLie.Space G) (hz : z ∈ LieAlgebra.center k (RationalLie.Space G))
    (ht : d = 0 ∨ ∃ H Y, IsSl2Triple H d Y)
    (hn : ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
      IsNilpotent (ρ.kernelDifferential k (z + d))) : z = 0 := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k G inferInstance inferInstance
  let V := Fin n → k
  let dρ : RationalLie.Space G →ₗ⁅k⁆ Module.End k V :=
    (lieEquivMatrix' (R := k) (n := Fin n)).symm.toLieHom.comp (ρ.kernelDifferentialLieHom k)
  have hsum : IsNilpotent (dρ (z + d)) :=
    (hn n ρ).map (Matrix.toLinAlgEquiv' (R := k) (n := Fin n))
  have hd : IsNilpotent (dρ d) := by
    rcases ht with rfl | ⟨H, Y, ht⟩
    · rw [map_zero]
      exact ⟨1, pow_one _⟩
    · apply nilpotent_of_weight_two (dρ H)
      rw [← dρ.map_lie, ht.lie_h_e_nsmul, map_nsmul]
  have hc : Commute (dρ (z + d)) (dρ d) := by
    apply sub_eq_zero.mp
    rw [← LieRing.of_associative_ring_bracket, ← dρ.map_lie, ← lie_skew, lie_add,
      hz d, lie_self, zero_add, neg_zero, map_zero]
  have hnz := hc.isNilpotent_sub hsum hd
  rw [map_add, add_sub_cancel_right] at hnz
  let A : Submodule k (Module.End k V) := Submodule.span k {dρ z}
  have hnil : ∀ a ∈ A, IsNilpotent a := by
    intro a ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact hnz.smul t
  have hsub : ∀ a ∈ A, ∃ Y : lieKernel G k, Matrix.toLin' (ρ.tangentMatrix k Y) = a := by
    intro a ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨(t • z).toMul, map_smul dρ t z⟩
  have hbr : ∀ (Y : lieKernel G k), ∀ a ∈ A,
      Matrix.toLin' (ρ.tangentMatrix k Y) * a - a * Matrix.toLin' (ρ.tangentMatrix k Y) ∈ A := by
    intro Y a ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ha
    change ⁅dρ (Additive.ofMul Y), t • dρ z⁆ ∈ A
    rw [← map_smul dρ, ← dρ.map_lie, lie_smul, hz _, smul_zero, map_zero]
    exact A.zero_mem
  have h : z.toMul = 1 :=
    MatrixRepresentation.eq_one_of_nilpotent_normalized hrad ρ hρ A hnil hsub hbr z.toMul
      (Submodule.mem_span_singleton_self (dρ z))
  exact congrArg (Additive.ofMul : lieKernel G k → RationalLie.Space G) h

end Group

end RaoLie

set_option maxHeartbeats 1000000 in
theorem raoLieStructure : RaoLieStructureStatement.{u} := by
  intro k _ _ G _ hG
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  let L := RationalLie.Space G
  have : HasCentralRadical k L := hasCentralRadical_of_isConnectedReductive G hG
  constructor
  · obtain ⟨β, hs, hnd, hi, hfix⟩ := RaoLie.exists_form
      (Module.finBasis k (LieAlgebra.center k L : Submodule k L))
    exact ⟨β, hs, hnd, hi, fun g => hfix (RationalLie.conjugation G g) (RaoLie.smul_center g)⟩
  · intro X hX
    have hmem : X ∈ (LieAlgebra.center k L : Submodule k L) ⊔
        (derivedSeries k L 1 : Submodule k L) := by
      rw [(isCompl_center_derived (k := k) (L := L)).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hmem
    have hc : z ∈ LieAlgebra.center k L := hz
    have hn := RaoLie.nilpotent_ad (finiteCoordinates G) (z + d)
      (hX _ (adjointRepresentation (finiteCoordinates G)))
    have hzero : LieAlgebra.ad k L z = 0 := by
      ext y
      rw [LieAlgebra.ad_apply, ← lie_skew, hc y, neg_zero, LinearMap.zero_apply]
    rw [map_add, hzero, zero_add] at hn
    have ht : d = 0 ∨ ∃ H Y : L, IsSl2Triple H d Y :=
      or_iff_not_imp_left.mpr (RaoLie.derived_triple d hd hn)
    rw [RaoLie.center_component_zero hG.hasTrivialUnipotentRadical z d hc ht hX, zero_add]
    exact ht

end Langlands.TraceFormula.Local

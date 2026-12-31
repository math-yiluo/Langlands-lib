import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Module
import Langlands.TraceFormula.Local.RaoCocharacterStatement
import Langlands.TraceFormula.Local.RaoLieStructureProof
import Langlands.GroupScheme.Reductive.CharZeroSemisimplicity.NilpotentIdeal
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterWeights
import Langlands.GroupScheme.Lie.UnipotentTangent
import Langlands.GroupScheme.Torus.ZeroDifferential
import Langlands.GroupScheme.Rational.SemigroupIntersectionGeometry
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # Integrating the diagonal of a rational triple -/

noncomputable section
set_option autoImplicit false
namespace Langlands.TraceFormula.Local.RaoSl2

open Module
variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- The three commutation identities in a representation. -/
structure Relations (H E F : Module.End k V) : Prop where
  ef : ∀ x, E (F x) = F (E x) + H x
  he : ∀ x, H (E x) = E (H x) + (2 : k) • E x
  hf : ∀ x, H (F x) = F (H x) - (2 : k) • F x

namespace Relations
variable {H E F : Module.End k V} (h : Relations H E F)
include h

omit [CharZero k] in
theorem raise (x : V) (n : ℕ) :
    H ((E ^ n) x) = (E ^ n) (H x) + ((n : k) * 2) • (E ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, h.he, ih, map_add, map_smul,
      Module.End.mul_apply, Nat.cast_succ]
    module

omit [CharZero k] in
theorem lower (x : V) (n : ℕ) :
    E ((F ^ (n + 1)) x) = (F ^ (n + 1)) (E x) +
      ((n : k) + 1) • (F ^ n) (H x - (n : k) • x) := by
  induction n generalizing x with
  | zero => simp [h.ef]
  | succ n ih =>
    rw [pow_succ F (n + 1), Module.End.mul_apply, ih, h.hf, h.ef,
      Module.End.mul_apply, map_add, pow_succ F n, Nat.cast_succ]
    simp only [Module.End.mul_apply, map_sub, map_smul]
    module

omit h in
def primitives (H E : Module.End k V) (n : ℕ) : Submodule k V :=
  Submodule.span k {x | E x = 0 ∧ ∃ i : ℕ, i < n ∧ H x = (i : k) • x}

omit h in
theorem primitive_preimage (n : ℕ) (x : V) (hx : x ∈ primitives H E n) :
    ∃ y ∈ primitives H E n, E y = 0 ∧ H y - (n : k) • y = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨he, i, hi, hix⟩ := hx
    have hne : (i : k) - (n : k) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi.ne)
    refine ⟨((i : k) - n)⁻¹ • x, Submodule.smul_mem _ _
      (Submodule.subset_span ⟨he, i, hi, hix⟩), by rw [map_smul, he, smul_zero], ?_⟩
    rw [map_smul, hix, smul_comm (n : k), ← smul_sub, ← sub_smul, inv_smul_smul₀ hne]
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hea, rfl⟩ := hx
    obtain ⟨b, hb, heb, rfl⟩ := hy
    exact ⟨a + b, Submodule.add_mem _ ha hb, by simp [hea, heb], by
      rw [map_add, smul_add]; abel⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, hea, rfl⟩ := hx
    exact ⟨c • a, Submodule.smul_mem _ _ ha, by simp [hea], by
      rw [map_smul, smul_comm (n : k), smul_sub]⟩

theorem primitive (n : ℕ) (x : V) (hx : E x = 0) (hn : (F ^ n) x = 0) :
    x ∈ primitives H E n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    exact hn.symm ▸ Submodule.zero_mem _
  | succ n ih =>
    have he : E (H x - (n : k) • x) = 0 := by
      rw [map_sub, map_smul, ← sub_eq_iff_eq_add.mpr (h.he x), hx, map_zero,
        smul_zero, smul_zero, sub_zero, sub_zero]
    have hf := h.lower x n
    rw [hn, hx, map_zero, map_zero, zero_add] at hf
    have hne : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨y, hy, hey, hyx⟩ := primitive_preimage n _
      (ih _ he ((smul_eq_zero.mp hf.symm).resolve_left hne))
    have hy' : y ∈ primitives H E (n + 1) := by
      refine Submodule.span_mono ?_ hy
      rintro v ⟨hv, i, hi, hi'⟩
      exact ⟨hv, i, Nat.lt_succ_of_lt hi, hi'⟩
    have hxy : x - y ∈ primitives H E (n + 1) := by
      refine Submodule.subset_span ⟨by rw [map_sub, hx, hey, sub_zero], n, Nat.lt_succ_self n, ?_⟩
      rw [map_sub, smul_sub]
      rw [sub_eq_iff_eq_add.mp hyx]
      abel
    simpa using Submodule.add_mem _ hxy hy'

omit h in
def weights (H : Module.End k V) : Submodule k V :=
  Submodule.span k {x | ∃ i : ℤ, H x = (i : k) • x}

local notation "W" => weights H
local notation "U" => Submodule.map E (weights H)

omit h [CharZero k] in
theorem stable {T : Module.End k V} (d : ℤ)
    (ht : ∀ x, H (T x) = T (H x) + (d : k) • T x) {x : V} (hx : x ∈ W) :
    T x ∈ W := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi⟩ := hx
    exact Submodule.subset_span ⟨i + d, by rw [ht, hi, map_smul, Int.cast_add, add_smul]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [CharZero k] in
theorem stable_E {x : V} (hx : x ∈ W) : E x ∈ W :=
  stable 2 (fun y => by rw [h.he, Int.cast_ofNat]) hx

omit [CharZero k] in
theorem stable_F {x : V} (hx : x ∈ W) : F x ∈ W :=
  stable (-2) (fun y => by rw [h.hf, Int.cast_neg, Int.cast_ofNat, neg_smul, sub_eq_add_neg]) hx

omit [CharZero k] in
theorem stable_F_pow (n : ℕ) {x : V} (hx : x ∈ W) : (F ^ n) x ∈ W := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact h.stable_F ih

omit [CharZero k] in
theorem stable_E_pow (n : ℕ) {x : V} (hx : x ∈ W) : (E ^ n) x ∈ W := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact h.stable_E ih

omit h in
def step (E F : Module.End k V) (n : ℕ) (x : V) := (F ^ n) ((E ^ (n + 1)) x)

omit [CharZero k] in
theorem step_eq (n r : ℕ) (x : V) :
    E ((F ^ (n+1)) ((E ^ (n+1)) x)) = step E F (n+1) x +
      ((n : k) + 1) • (step E F n (H x - (r : k) • x) +
        ((r : k) + n + 2) • step E F n x) := by
  rw [h.lower, h.raise]
  unfold step
  rw [pow_succ' E (n+1), Module.End.mul_apply, Nat.cast_succ]
  simp only [map_sub, map_smul, map_add]
  module

omit [CharZero k] in
theorem step_mem (n : ℕ) {x : V} (hx : x ∈ W) : step E F n x ∈ U := by
  induction n generalizing x with
  | zero => simpa [step] using (show E x ∈ U from ⟨x, hx, rfl⟩)
  | succ n ih =>
    have hH : H x ∈ W := stable 0 (fun y => by simp) hx
    rw [eq_sub_iff_add_eq.mpr (h.step_eq n 0 x).symm]
    exact Submodule.sub_mem _ ⟨_, h.stable_F_pow _ (h.stable_E_pow _ hx), rfl⟩
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (ih (Submodule.sub_mem _ hH (Submodule.smul_mem _ _ hx)))
        (Submodule.smul_mem _ _ (ih hx))))

theorem lift (hE : IsNilpotent E) (r : ℕ) (x : V) (hx : E x ∈ W)
    (hr : H x - (r : k) • x ∈ W) : E x ∈ U := by
  obtain ⟨m, hm⟩ := hE
  have htop : step E F m x ∈ U := by
    rw [step, pow_succ, hm, zero_mul, LinearMap.zero_apply, map_zero]
    exact Submodule.zero_mem _
  have hdown (n : ℕ) (hn : step E F (n+1) x ∈ U) : step E F n x ∈ U := by
    have he : E ((F ^ (n+1)) ((E ^ (n+1)) x)) ∈ U := by
      refine ⟨_, h.stable_F_pow _ ?_, rfl⟩
      rw [pow_succ, Module.End.mul_apply]
      exact h.stable_E_pow _ hx
    rw [h.step_eq n r x] at he
    have ha : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hb : (r : k) + n + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r+n+1)
    exact ((U).smul_mem_iff hb).mp (((U).add_mem_iff_right (h.step_mem n hr)).mp
      (((U).smul_mem_iff ha).mp (((U).add_mem_iff_right hn).mp he)))
  have hzero : step E F 0 x ∈ U := Nat.decreasingInduction
    (motive := fun n _ => step E F n x ∈ U) (fun n _ => hdown n) htop (Nat.zero_le m)
  simpa [step] using hzero

theorem mem_of_raise_mem (hE : IsNilpotent E) (hF : IsNilpotent F)
    {x : V} (hx : E x ∈ W) : x ∈ W := by
  have hF' := hF
  obtain ⟨m, hm⟩ := hF'
  have hn : (F ^ m) x ∈ W := by rw [hm, LinearMap.zero_apply]; exact Submodule.zero_mem _
  clear hm
  induction m generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    have he : E (H x - (n : k) • x) ∈ W := by
      rw [map_sub, map_smul, ← sub_eq_iff_eq_add.mpr (h.he x)]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (stable 0 (fun y => by simp) hx) (Submodule.smul_mem _ _ hx)) (Submodule.smul_mem _ _ hx)
    have hlow := h.stable_E hn
    rw [h.lower] at hlow
    have ha : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hr := ih he (((W).smul_mem_iff ha).mp
      (((W).add_mem_iff_right (h.stable_F_pow _ hx)).mp hlow))
    obtain ⟨y, hy, hyx⟩ := h.lift hE n x hx hr
    obtain ⟨t, ht⟩ := hF
    have hp := h.primitive t (x-y) (by rw [map_sub, hyx, sub_self])
      (by rw [ht, LinearMap.zero_apply])
    have hw : x - y ∈ W := by
      refine Submodule.span_mono ?_ hp
      rintro v ⟨_, i, _, hi⟩
      exact ⟨i, by simpa using hi⟩
    simpa using Submodule.add_mem _ hw hy

theorem weights_eq_top (hE : IsNilpotent E) (hF : IsNilpotent F) : W = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hE' := hE
  obtain ⟨m, hm⟩ := hE'
  have htop : (E ^ m) x ∈ W := by rw [hm, LinearMap.zero_apply]; exact Submodule.zero_mem _
  have hzero : (E ^ 0) x ∈ W := Nat.decreasingInduction
    (motive := fun n _ => (E ^ n) x ∈ W) (fun n _ hn => by
      rw [pow_succ', Module.End.mul_apply] at hn
      exact h.mem_of_raise_mem hE hF hn) htop (Nat.zero_le m)
  simpa using hzero

omit h in
theorem basis {I : Type*} [Fintype I] [DecidableEq I]
    {A B C : Module.End k (I → k)} (habc : Relations A B C)
    (hB : IsNilpotent B) (hC : IsNilpotent C) :
    ∃ (b : Module.Basis I k (I → k)) (e : I → ℤ), ∀ i, A (b i) = (e i : k) • b i := by
  classical
  let S := {x | ∃ i : ℤ, A x = (i : k) • x}
  obtain ⟨t, ht, hst, hli⟩ := exists_linearIndependent k S
  have htop : ⊤ ≤ Submodule.span k (Set.range ((↑) : t → (I → k))) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hst]
    exact (habc.weights_eq_top hB hC).ge
  let b₀ := Module.Basis.mk hli htop
  let e := b₀.indexEquiv (Pi.basisFun k I)
  let b := b₀.reindex e
  have hb (j : I) : b j ∈ S := by
    rw [show b j = ((e.symm j : t) : I → k) by
      simp only [b, Module.Basis.reindex_apply, b₀, Module.Basis.mk_apply]]
    exact ht (e.symm j).property
  exact ⟨b, fun j => (hb j).choose, fun j => (hb j).choose_spec⟩

end Relations
end Langlands.TraceFormula.Local.RaoSl2

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme GroupScheme.Lie Endoscopy.Weighted
open scoped GroupScheme.Lie.FieldLie

universe u
attribute [local instance 100] LieRing.ofAssociativeRing
namespace RaoSl2

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom]

theorem gm_surjective (X : lieKernel (Gm (Spec (CommRingCat.of k))).toGrp k) :
    ∃ a : k, X = gmInfinitesimal a := by
  let u := Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k (DualNumber k)) X.val
  refine ⟨u.val.snd, Subtype.ext ?_⟩
  apply (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k (DualNumber k))).injective
  rw [gmInfinitesimal_value]
  have h := congrArg (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k k)) X.property
  change Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k k)
    (GroupScheme.affinePointMap _ (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)) X.val) =
    Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k k) 1 at h
  rw [Gm.affineUnitsEquiv_naturality, map_one] at h
  apply Units.ext
  exact TrivSqZeroExt.ext (congrArg Units.val h) rfl

open GroupScheme.GeneralLinear GroupScheme.GeneralLinear.DualNumber in
set_option maxHeartbeats 1000000 in
theorem diagonal_tangent {n : ℕ} (σ : MatrixRepresentation G (Fin n))
    (e : Fin n → ℤ) (H : RationalLie.Space G)
    (h : σ.tangentMatrix k H.toMul = Matrix.diagonal (fun i => (e i : k))) (a : k) :
    (gmInfinitesimal a).val ≫ (diagonalCocharacter (Fin n) (CommRingCat.of k) e).hom.hom =
      (a • H).toMul.val ≫ σ.hom.hom := by
  apply (affinePointsEquiv (Fin n) (CommRingCat.of k)
    (CommAlgCat.of k (DualNumber k))).injective
  change cocharacterUnitsHom (diagonalCocharacter (Fin n) (CommRingCat.of k) e)
    (DualNumber k) (splitTorus.infinitesimalUnit k a) =
      σ.affineMatrix (CommAlgCat.of k (DualNumber k)) (a • H).toMul.val
  rw [cocharacterUnitsHom_diagonalCocharacter, MatrixRepresentation.affineMatrix_lieKernel]
  change _ = matrixUnit (σ.kernelDifferential k (a • H))
  change σ.kernelDifferential k H = _ at h
  rw [map_smul, h]
  apply Units.ext
  rw [coe_diagonalUnits, matrixUnit_val]
  ext i j : 1
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, splitTorus.infinitesimalUnit_zpow,
      Matrix.add_apply, Matrix.one_apply_eq, epsilonMatrix_apply, Matrix.smul_apply,
      smul_eq_mul, mul_comm a]
    ext <;> simp [splitTorus.infinitesimalUnit]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

variable [CharZero k]

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 1500000 in
theorem lift {n : ℕ} (σ : MatrixRepresentation G (Fin n)) (hσ : IsClosedSubgroup σ)
    (e : Fin n → ℤ) (H : RationalLie.Space G)
    (h : σ.tangentMatrix k H.toMul = Matrix.diagonal (fun i => (e i : k))) :
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, cocharacterLieVector χ = H := by
  let T := (Gm (Spec (CommRingCat.of k))).toGrp
  have ht : IsSplitTorus T := isSplitTorus_gm
  have : IsAffineHom T.X.hom := ht.isAffineHom
  have : Smooth T.X.hom := ht.smooth
  have : ConnectedSpace T.X.left := ht.connectedSpace
  let d := GeneralLinear.diagonalCocharacter (Fin n) (CommRingCat.of k) e
  let P := (SubgroupFunctor.range σ).comap d
  have hfull : RelativeRoot.tangentSubmodule P = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro X
    obtain ⟨a, ha⟩ := gm_surjective X.toMul
    rw [RelativeRoot.mem_tangentSubmodule, ha, SubgroupFunctor.mem_comap]
    exact ⟨(a • H).toMul.val, (diagonal_tangent σ e H h a).symm⟩
  have hr : (SubgroupFunctor.range σ).IsRepresentedBy σ := ⟨hσ.mono_overHom, rfl⟩
  have hj := hr.comap_subgroupIntersectionFst hσ d
  have hc := isClosedSubgroup_subgroupIntersectionFst d hσ
  let j := subgroupIntersectionFst d σ
  let : IsClosedImmersion j.hom.hom.left := hc
  have ha : IsAffineHom (subgroupIntersection d σ).X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have hf : LocallyOfFiniteType (subgroupIntersection d σ).X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have hle : SubgroupFunctor.range d ≤ SubgroupFunctor.range σ :=
    SubgroupFunctor.range_le_iff_comap_eq_top.mpr
      (RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top j hj hc
        (affineCartierSmooth k _ ha hf) hfull)
  let χ := hr.factorHom d hle
  refine ⟨χ, Additive.toMul.injective ?_⟩
  apply Subtype.ext
  change (gmInfinitesimal (1 : k)).val ≫ χ.hom.hom = H.toMul.val
  have : Mono σ.hom.hom := hσ.mono_overHom
  apply (cancel_mono σ.hom.hom).mp
  have hχ : χ ≫ σ = d := hr.factorHom_comp d hle
  rw [Category.assoc, ← Grp.comp_hom_hom, hχ]
  simpa only [one_smul] using diagonal_tangent σ e H h 1

omit [CharZero k] in
theorem of_triple {V : Type*} [AddCommGroup V] [Module k V]
    {A B C : Module.End k V} (hef : ⁅B, C⁆ = A)
    (hhe : ⁅A, B⁆ = 2 • B) (hhf : ⁅A, C⁆ = -(2 • C)) : Relations A B C := by
  rw [LieRing.of_associative_ring_bracket] at hef hhe hhf
  constructor
  · intro x
    exact (sub_eq_iff_eq_add'.mp (congrArg (fun f : Module.End k V => f x) hef))
  · intro x
    rw [two_smul]
    exact sub_eq_iff_eq_add'.mp (congrArg (fun f : Module.End k V => f x)
      (show A * B - B * A = B + B by rw [hhe, two_smul]))
  · intro x
    rw [two_smul, sub_eq_add_neg]
    exact sub_eq_iff_eq_add'.mp (congrArg (fun f : Module.End k V => f x)
      (show A * C - C * A = -(C + C) by rw [hhf, two_smul]))

end RaoSl2

open MatrixRepresentation in
set_option maxHeartbeats 1500000 in
theorem raoCocharacter : RaoCocharacterStatement.{u} := by
  intro k _ _ G _ _ H E F ht
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k G inferInstance inferInstance
  let dρ : RationalLie.Space G →ₗ⁅k⁆ Module.End k (Fin n → k) :=
    (lieEquivMatrix' (R := k) (n := Fin n)).symm.toLieHom.comp (ρ.kernelDifferentialLieHom k)
  have hB := RaoLie.nilpotent_of_weight_two (dρ H) (dρ E) (by
    rw [← dρ.map_lie, ht.lie_h_e_nsmul, map_nsmul])
  have hC := RaoLie.nilpotent_of_weight_two (dρ (-H)) (dρ F) (by
    rw [← dρ.map_lie, ht.symm.lie_h_e_nsmul, map_nsmul])
  have hrel : RaoSl2.Relations (dρ H) (dρ E) (dρ F) :=
    RaoSl2.of_triple (by rw [← dρ.map_lie, ht.lie_e_f])
      (by rw [← dρ.map_lie, ht.lie_h_e_nsmul, map_nsmul])
      (by rw [← dρ.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul])
  obtain ⟨b, e, hb⟩ := hrel.basis hB hC
  let σ := ρ.conjugate (basisCoordinatePoint b)
  have hσ : IsClosedSubgroup σ := hρ.comp_iso _
  apply RaoSl2.lift σ hσ e H
  ext i j
  rw [conjugate_basisCoordinatePoint_tangentMatrix_apply]
  change b.repr (dρ H (b j)) i = _
  rw [hb, map_smul, b.repr_self, Finsupp.smul_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Ne.symm hij]

end Langlands.TraceFormula.Local

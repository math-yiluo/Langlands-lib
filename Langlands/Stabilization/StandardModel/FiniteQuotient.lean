import Langlands.Stabilization.StandardModel.FiniteWeights
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # A finite barred matrix presentation -/

noncomputable section
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Generic Coefficient

variable {n : ℕ} (G : Subgroup (ComplexGL n)) [Finite G]

omit [Finite G] in
private theorem separates (x y : G) (h : y ≠ x) :
    ∃ i j, x.val.val i j ≠ y.val.val i j := by
  by_contra! he
  exact h (Subtype.ext (Units.ext (Matrix.ext he))).symm

private theorem point_polynomial (x : G) :
    ∃ p : MvPolynomial (Bool × Fin n × Fin n) ℂ, ∀ z : G,
      MvPolynomial.eval (fun u =>
        (if u.1 then z.val else z.val⁻¹).val u.2.1 u.2.2) p = if z = x then 1 else 0 := by
  let Y := {y : G // y ≠ x}
  let _ := Fintype.ofFinite Y
  choose i j hij using fun y : Y => separates G x y.val y.property
  let d (y : Y) (z : G) := z.val.val (i y) (j y) - y.val.val.val (i y) (j y)
  let p (y : Y) := (MvPolynomial.X (true,i y,j y) -
    MvPolynomial.C (y.val.val.val (i y) (j y))) * MvPolynomial.C (d y x)⁻¹
  refine ⟨∏ y, p y, ?_⟩
  intro z
  rw [map_prod]
  by_cases h : z = x
  · rw [ite_eq_left h, h]
    apply Finset.prod_eq_one
    intro y _
    simpa [p, d] using mul_inv_cancel₀ (sub_ne_zero.mpr (hij y))
  · rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨z,h⟩ : Y)) (by simp [p])

/-- Matrix entries interpolate arbitrary functions on a finite group. -/
theorem matrixRegular_of_finite (f : G → ℂ) : MatrixRegular G f := by
  let _ := Fintype.ofFinite G
  choose p hp using point_polynomial G
  refine ⟨∑ x, p x * MvPolynomial.C (f x), ?_⟩
  intro z
  rw [map_sum]
  simp_rw [map_mul, hp, MvPolynomial.eval_C]
  simp

private def permutationEmbedding (A : Type) [Group A] [Finite A] : A →* ComplexGL (Nat.card A) :=
  Matrix.permMatrixHom.toHomUnits.comp
    ((Finite.equivFin A).permCongrHom.toMonoidHom.comp (MulAction.toPermHom A A))

private theorem permutationEmbedding_injective (A : Type) [Group A] [Finite A] :
    Function.Injective (permutationEmbedding A) := by
  intro x y h
  let e := (Finite.equivFin A).permCongrHom
  let f := MulAction.toPermHom A A
  have hm : ((e (f x))⁻¹).permMatrix ℂ = ((e (f y))⁻¹).permMatrix ℂ := congrArg Units.val h
  have hp := PEquiv.toMatrix_injective hm
  have he : (e (f x))⁻¹ = (e (f y))⁻¹ := by
    apply Equiv.ext
    intro i
    exact Option.some.inj (congrArg (fun p => p i) hp)
  have hf := e.injective (inv_injective he)
  simpa [f] using DFunLike.congr_fun hf (1 : A)

variable (Z : Subgroup G) [Z.Normal]

/-- The quotient acts by left multiplication on its own elements. -/
def finiteProjection : G →* ComplexGL (Nat.card (G ⧸ Z)) :=
  (permutationEmbedding (G ⧸ Z)).comp (QuotientGroup.mk' Z)

theorem finiteProjection_ker : (finiteProjection G Z).ker = Z := by
  ext x
  rw [MonoidHom.mem_ker]
  change permutationEmbedding (G ⧸ Z) (QuotientGroup.mk' Z x) = 1 ↔ _
  rw [← map_one (permutationEmbedding (G ⧸ Z)),
    (permutationEmbedding_injective _).eq_iff]
  exact QuotientGroup.eq_one_iff x

private instance finite_image : Finite (finiteProjection G Z).range :=
  Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective (finiteProjection G Z))

private theorem finite_identity (H : Subgroup (ComplexGL n)) [Finite H] :
    Subgroup.connectedComponentOfOne H = ⊥ := by
  ext x
  change x ∈ connectedComponent (1 : H) ↔ x ∈ (⊥ : Subgroup H)
  simp

/-- An explicit matrix quotient for finite centralizers with central kernel. -/
def finiteBarred (Z : Subgroup G) (hz : Z ≤ Subgroup.center G) :
    Barred G (Z.map G.subtype) :=
  let _ := Subgroup.normal_of_le_center hz
  { m := Nat.card (G ⧸ Z)
    group := (finiteProjection G Z).range
    proj := (finiteProjection G Z).rangeRestrict
    quotient := by
      refine ⟨MonoidHom.rangeRestrict_surjective _, ?_, fun _ _ => matrixRegular_of_finite G _⟩
      rwa [MonoidHom.ker_rangeRestrict, finiteProjection_ker]
    kernel := by rw [MonoidHom.ker_rangeRestrict, finiteProjection_ker]
    reductive := reductive_of_finite _
    component_image := by rw [finite_identity, finite_identity, Subgroup.map_bot] }

/-- Divide out the fixed centre when the parameter centralizer is finite. -/
def ParameterImage.barredOfFinite {W P : Type*} [Group W] [Group P]
    {L : MatrixLGroup W} (ψ : ParameterImage L P) [Finite ψ.centralizer] :
    Barred ψ.centralizer (fixedG L.untwisted) := by
  have he : ψ.scalars.map ψ.centralizer.subtype = fixedG L.untwisted := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x,ψ.fixed_le hx⟩, hx, rfl⟩
  rw [← he]
  exact finiteBarred _ _ ψ.scalars_central

private theorem finite_torus (T : BasedTorus G) : T.T = ⊥ :=
  bot_unique (T.le.trans (neutral_of_finite G).le)

private theorem rank_empty (T : BasedTorus G) : IsEmpty (Fin T.chart.rank) := by
  constructor
  intro i
  have ht (t : T.T) : t.val = 1 :=
    Subgroup.mem_bot.mp ((finite_torus G T).le t.property)
  have he : (fun _ : Fin T.chart.rank => (1 : ℂˣ)) = fun _ => (-1 : ℂˣ) := by
    apply T.chart.coord.injective
    exact Subtype.ext ((ht _).trans (ht _).symm)
  have hn := congrArg Units.val (congrFun he i)
  change (1 : ℂ) = -1 at hn
  norm_num at hn

/-- In any Weyl enumeration of a subset of a finite group, each matrix
appears exactly once. -/
def finiteRepEquiv {U : Set (ComplexGL n)} (D : WeylFibre G U) : D.W ≃ U := by
  have h (x : U) : ∃! w, D.rep w = x.val := by
    have hn : x.val ∈ Subgroup.normalizer (D.base.T : Set _) := by
      rw [finite_torus G D.base]
      apply Subgroup.mem_normalizer_iff.mpr
      intro y
      simp [mul_inv_eq_one]
    simpa only [finite_torus G D.base, Subgroup.mem_bot, inv_mul_eq_one] using
      D.complete x.val x.property hn
  refine Equiv.ofBijective (fun w => ⟨D.rep w,(D.mem w).1⟩) ⟨?_,?_⟩
  · intro v w he
    exact (h ⟨D.rep w,(D.mem w).1⟩).unique (congrArg Subtype.val he) rfl
  · intro x
    obtain ⟨w,hw,_⟩ := h x
    exact ⟨w,Subtype.ext hw⟩

theorem finite_iWeight {U : Set (ComplexGL n)} (D : WeylFibre G U) (hU : U.Nonempty) :
    iWeight D = 1 := by
  let _ := D.finite
  have : IsEmpty (Fin D.base.chart.rank) := rank_empty G D.base
  have hp : D.base.positive = ∅ := by
    obtain ⟨v,_,hv⟩ := D.base.chamber
    exact Finset.eq_empty_of_forall_notMem fun α ha =>
      ((hv α).mp ha).1.1 (Subsingleton.elim _ _)
  obtain ⟨x,hx⟩ := hU
  have : Nonempty D.W := ⟨(finiteRepEquiv G D).symm ⟨x,hx⟩⟩
  simp [iWeight, weylWeight, rootSign, hp, Matrix.det_isEmpty]

namespace Barred

variable {m : ℕ} {H Z : Subgroup (ComplexGL m)} [Finite H] (B : Barred H Z)

private theorem group_finite : Finite B.group :=
  Finite.of_surjective _ B.quotient.1

theorem component_of_finite (x : B.Components) :
    B.component x = {(Quotient.out x).val} := by
  have := B.group_finite
  ext g
  simp [component, Component, neutral_of_finite B.group, mul_inv_eq_one]

theorem iPsi_of_finite (h : SigmaEnumerations) (x : B.Components) :
    B.iPsi h x = 1 := by
  have := B.group_finite
  have hw := finite_iWeight B.group (B.weyl h x) (by rw [B.component_of_finite]; simp)
  change (B.iPsi h x : ℝ) = 1 at hw
  exact_mod_cast hw

theorem sigmaPsi_of_finite (σ : Sigma) : B.sigmaPsi σ = σ (n := B.m) ⊥ := by
  have := B.group_finite
  rw [sigmaPsi, neutral_of_finite B.group]

theorem ePsi_of_finite (h : SigmaEnumerations) (σ : Sigma) (x : B.Components) :
    B.ePsi h σ x = σ (n := B.m) ⊥ := by
  have := B.group_finite
  let s := Quotient.out x
  have hR := B.ellReps_spec h x
  rw [B.component_of_finite] at hR
  have he : B.ellReps h x = {s.val} := by
    have ha (r) (hr : r ∈ B.ellReps h x) : r = s.val := (hR.1 r hr).1
    obtain ⟨r,⟨hr,_⟩,_⟩ := hR.2 s.val rfl (finite_elliptic B.group s.property)
    ext t
    rw [Finset.mem_singleton]
    exact ⟨ha t, fun ht => (ht.trans (ha r hr).symm).symm ▸ hr⟩
  unfold ePsi
  rw [finite_eWeight B.group, he, Finset.card_singleton, Nat.cast_one, one_mul]

end Barred

end Langlands.Stabilization.StandardModel

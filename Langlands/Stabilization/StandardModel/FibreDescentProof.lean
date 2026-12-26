import Langlands.Stabilization.StandardModel.FibreDescent

/-! # Proof of critical fibre descent -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Global Global.HeckeData Coefficient FibreComparison

universe u v

namespace FibreDescent

private theorem chooseRegular (he : SigmaEnumerations) (ht : TorusComparisonStatement)
    (hr : RankOneStatement.{u,v}) : Choice := by
  intro n S Z B hf h x
  let g := Quotient.out x
  rcases h with h | r
  · have hp : g.val ^ Nat.card B.Components ∈ neutral B.group := by
      refine ⟨g ^ Nat.card B.Components, ?_, Subgroup.coe_pow _ _ _⟩
      apply (QuotientGroup.eq_one_iff _).mp
      change (QuotientGroup.mk' (Subgroup.connectedComponentOfOne B.group))
        (g ^ Nat.card B.Components) = 1
      rw [map_pow]
      exact pow_card_eq_one'
    let D := B.weyl he x
    have hc := (ht B.group h g.val g.property ⟨_, Nat.card_pos, hp⟩ D).1
    let _ := D.finite
    have hD : Fintype.card D.W = 1 := hc
    let _ : Subsingleton D.W := Fintype.card_le_one_iff_subsingleton.mp hD.le
    exact ⟨D, fun _ _ _ _ => Subsingleton.elim _ _⟩
  · obtain ⟨M⟩ := r
    obtain ⟨D, _, _, _, hu, _⟩ := hr.1 B.group M g.val g.property
    exact ⟨D, fun _ _ hi hj => hu.unique hi hj⟩

variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {σ : Symmetries F Z.G}
    {n : ℕ} {A : Subgroup (ComplexGL n)} {s z : ComplexGL n}
    {b : ComplexGL n → Z.D.symmetric σ →ₗ[ℂ] ℂ}

private theorem viaLevi (H : Levi Z σ A s z b) (v : fixedTorus A s) :
    b (z * (v.val * s)) = b (z * s) := by
  ext f
  obtain ⟨y, hy, ey⟩ := H.matching v f
  obtain ⟨w, hw, ew⟩ := H.matching 1 f
  rw [Subgroup.coe_one, one_mul] at ew
  rw [ey, ew, H.induction, H.induction]
  exact H.stable _ _ ((H.compatible _ _ _ hy).symm.trans (H.compatible _ _ _ hw))

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F} {X : ComponentForms ψ Z.D σ p}
    {T : Fibres X} {x : ψ.Components}

private theorem central (hp : ParameterImageStatement.{u,v,0}) (g : ComplexGL X.barred.m)
    (hg : g ∈ neutral X.barred.group) :
    g * (X.barred.proj ψ.distinguished).val = (X.barred.proj ψ.distinguished).val * g := by
  obtain ⟨k, _, rfl⟩ := hg
  obtain ⟨y, hy⟩ := X.barred.quotient.1 k
  have h := congrArg X.barred.proj (Subgroup.mem_center_iff.mp (hp ψ).2.1 y)
  rw [map_mul, map_mul, hy] at h
  exact congrArg Subtype.val h

private theorem transfer (ht : FixedTorusStatement) (hp : ParameterImageStatement.{u,v,0})
    (B : Endoscopic (Z := Z) X T x) (r : ComplexGL X.barred.m) (hr : r ∈ T.reps x) :
    T.endo x r = B.b ((X.barred.proj ψ.distinguished).val * B.s) := by
  let z := (X.barred.proj ψ.distinguished).val
  have conj (g : ComplexGL X.barred.m) (hg : g ∈ neutral X.barred.group) (y : ComplexGL X.barred.m) :
      B.b (z * (g * y * g⁻¹)) = B.b (z * y) := by
    rw [← mul_assoc, ← mul_assoc, ← central (X := X) hp g hg, mul_assoc g z, B.iso g hg]
  obtain ⟨g, hg, t, ht', he⟩ := B.based r hr
  obtain ⟨u, hu, v, hv, hv'⟩ := ht B.base.T B.base.chart B.s B.normalizes B.finiteOrder t ht'
  rw [B.translated r hr, ← conj g hg r, he, hv', conj u (B.base.le hu),
    viaLevi B.levi ⟨v,hv⟩]

private theorem descend (ht : FixedTorusStatement) (hp : ParameterImageStatement.{u,v,0}) :
    Descent.{u,v} := by
  intro F _ _ Z σ W _ L P _ ψ p X T hs ho he
  constructor
  · intro x w hw f
    obtain ⟨j, hj, A, ha, hprod⟩ := (ho x).2 ⟨w, hw⟩
    have u := (hs Z.D σ p X.split).2 (X.opHere x) (X.opAway x)
    have h : A = X.op hs x := u.unique hprod u.exists.choose_spec
    rw [(ho x).1 w j hw hj, ha, h]
  · intro x r hr f
    obtain ⟨B⟩ := he x ⟨r, hr⟩
    have u := (hs Z.D σ p X.split).2 (X.endoHere (ψ.s * x)) (X.endoAway (ψ.s * x))
    have h : B.b ((X.barred.proj ψ.distinguished).val * B.s) = X.endo hs (ψ.s * x) :=
      u.unique B.product u.exists.choose_spec
    rw [transfer ht hp B r hr, h]

end FibreDescent

theorem fibreDescent : FibreDescentStatement.{u,v} :=
  ⟨FibreDescent.chooseRegular, FibreDescent.descend⟩

end Langlands.Stabilization.StandardModel

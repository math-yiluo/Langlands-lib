import Langlands.TraceFormula.GeometricKernel.RegularLeviClasses
import Langlands.TraceFormula.GeometricKernel.ParameterCone

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic TwistedParabolic.OrbitCones GeometricKernel GeometricKernel.Adelic
  RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)
  (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "d₀" => Subtype.val (regularPoint s)
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "cut" => fun I p y => tauHat D.reductive D.maximal D.reflections b.perm I (ht y - p)
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)
local notation "e₀" => fun I => flagLeviClassEquiv D.reductive D.maximal D.generic b hb I hθ s
local notation "O₀" => fun I => regularLeviClasses b I s

variable (I : Index b.perm) (p : V D.torus) (x : AdelicGroupPoints F G)

/-- A rational twisted Levi class contributes when it is reached by a transporter
satisfying the strict cutoff. -/
def leviCutoff (o : O₀ I) : ℤ :=
  if ∃ u : Γ, u.val * d₀ * ((τ) u.val)⁻¹ ∈ o.val ∧ cut I p (u.val * x) = 1 then 1 else 0

local notation "c₀" => leviCutoff D b s

private theorem cutoff_transport (q : incidentFlags b I s) (u : Γ)
    (hu : u.val * d₀ * ((τ) u.val)⁻¹ ∈ (e₀ I q).val) :
    cut I p (u.val * x) = cut I p (t₀ I q * x) := by
  have hm := (mem_flagLeviClass_iff D.reductive D.maximal D.generic b hb I hθ s q u).mp hu
  have hp := levi_le_parabolic D.i D.ν (roots b.perm I) hm
  have h := ExpansionProof.twistedTauHat_mul_left D.reductive D.maximal D.generic D.reflections
    D.iwasawa D.restriction b.perm I hp p (t₀ I q * x)
  rw [mul_assoc u.val,inv_mul_cancel_left] at h
  exact h

set_option maxHeartbeats 700000 in
theorem leviCutoff_flagLeviClass (q : incidentFlags b I s) :
    c₀ I p x (e₀ I q) = cut I p (t₀ I q * x) := by
  unfold leviCutoff
  split
  · rename_i h
    obtain ⟨u,hu,hc⟩ := h
    exact hc.symm.trans (D.cutoff_transport b hθ hb s I p x q u hu)
  · rename_i hn
    have h : cut I p (t₀ I q * x) ≠ 1 := by
      intro hc
      let t := flagLift D.reductive D.maximal D.generic b hb I hθ s q
      exact hn ⟨t,(mem_flagLeviClass_iff D.reductive D.maximal D.generic b hb I hθ s q t).mpr
        (by simp [t]),hc⟩
    simp only [tauHat,strict] at h ⊢
    split
    · rename_i hh
      exact (h (ite_eq_left hh)).elim
    · rfl

include hθ hb in
/-- Every transporter into a given Levi class yields the same cutoff. -/
theorem leviCutoff_eq (o : O₀ I) (u : Γ)
    (hu : u.val * d₀ * ((τ) u.val)⁻¹ ∈ o.val) : c₀ I p x o = cut I p (u.val * x) := by
  obtain ⟨q,rfl⟩ := (e₀ I).surjective o
  exact (D.leviCutoff_flagLeviClass b hθ hb s I p x q).trans
    (D.cutoff_transport b hθ hb s I p x q u hu).symm

/-- A finite indexing of all Levi classes of one type inside the regular class. -/
@[instance_reducible] def leviClassFintype : Fintype (O₀ I) :=
  (finite_regularLeviClasses D.reductive D.maximal D.generic b hb I hθ s).fintype

local notation "f₀" => leviClassFintype D b hθ hb s

/-- The integer-valued alternating sum over standard twisted parabolics and rational Levi classes. -/
def regularLeviSum : ℤ :=
  letI := indices D.reductive D.maximal b.perm
  letI := f₀
  ∑ I : Index b.perm, (-1 : ℤ) ^ exponent b.perm I * ∑ o : O₀ I, c₀ I p x o

set_option maxHeartbeats 800000 in
theorem flagWeight_eq_regularLeviSum :
    flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction p (d₀) x =
      (D.regularLeviSum b hθ hb s p x : ℂ) := by
  let := indices D.reductive D.maximal b.perm
  let := f₀
  rw [flagWeight_eq_levi_sum D.reductive D.maximal D.generic b hb hθ s D.reflections,
    regularLeviSum]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  let := (finite_incidentFlags D.reductive D.maximal D.generic b hb i hθ s).fintype
  rw [tsum_fintype,← Equiv.sum_comp (e₀ i)]
  exact Finset.sum_congr rfl fun q _ => congrArg (Int.cast : ℤ → ℂ)
    (D.leviCutoff_flagLeviClass b hθ hb s i p x q).symm

include hθ hb in
set_option maxHeartbeats 800000 in
/-- The same bound works on the entire adelic group and for every parameter. -/
theorem norm_flagWeight_le_leviCard :
    ‖flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction p (d₀) x‖ ≤
    letI := indices D.reductive D.maximal b.perm
    ∑ I : Index b.perm, (Nat.card (O₀ I) : ℝ) := by
  let := indices D.reductive D.maximal b.perm
  let := f₀
  rw [D.flagWeight_eq_regularLeviSum b hθ hb,regularLeviSum]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ o : O₀ i, ‖(c₀ i p x o : ℂ)‖ ≤ 1 := by
    intro o
    unfold leviCutoff
    split <;> simp
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ) (fun o _ => h o)

end Langlands.TraceFormula.Ordinary.Truncation.Data

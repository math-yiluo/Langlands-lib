import Langlands.Stabilization.StandardModel.LevelComparison

/-! # Proof of the fixed level comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Global HeckeSpectrum Endoscopy.Generic Coefficient FibreComparison

universe u v w i r k p q t o

namespace LevelComparison

private theorem spectralEq (ls : LevelSums.Spectral.{u,v,k,r}) (wr : WeylRegroupingStatement.{u,v})
    {F : Type} [Field F] [NumberField F] {Z : HeckeStage F}
    [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} {H : HeckeLevi Z V K}
    [Fintype K] [∀ j, Fintype (RegularClass (H.family.levi j))]
    {U : Finset (FinitePlace F)} {J : HeckeJoint Z U} {A : Set J.pairs} {f : Z.Level U}
    {I : Type} [Fintype I] {n : ℕ} {G : Subgroup (ComplexGL n)} {S : I → Set (ComplexGL n)}
    {D : ∀ x, WeylFibre G (S x)} {l κ : ℕ} {sign : I → ℂ} {op : ∀ x, (D x).W → ℂ}
    (R : RegularAt.{u,v,r,k} H J A f D l κ sign op) :
    H.remainder J A f = (l : ℂ) / κ / Fintype.card I *
      ∑ x, sign x * spectral (D x) (op x) := by
  rw [ls H J A f R.lifts R.d R.r₀ R.ε R.a R.proper,
    (wr D R.diag R.lifts κ R.d R.r₀ R.ε R.a sign op R.matchesAt).2.2, R.count]

private theorem ellipticEq (er : EndoscopicRegroupingStatement.{u,v,w})
    {E : Type i} {U : Finset E} {iota value : E → ℂ}
    {I : Type} [Group I] [Fintype I] {n : ℕ} {G : Subgroup (ComplexGL n)}
    {R : I → Finset (ComplexGL n)} {σ : Sigma} (hq : SigmaQuotient σ)
    {l κ : ℕ} {z : ComplexGL n} {m : I} {sign : I → ℂ} {endo : I → ComplexGL n → ℂ}
    (D : EllipticAt.{u,v,w,i} U iota value G R σ l κ z m sign endo) :
    EndoscopicRegrouping.lifted D.B D.L σ κ D.ε D.a = (l : ℂ) / κ / Fintype.card I *
      ∑ x, sign x * endoscopic σ G (R x) (endo x) := by
  rw [(er σ hq G R D.B D.e z m D.original D.ε D.a sign D.b D.L κ D.matchesAt).2,
    D.count]
  apply congrArg ((l : ℂ) / κ / Fintype.card I * ·)
  refine Finset.sum_congr rfl fun x _ => congrArg (sign x * ·) ?_
  unfold endoscopic
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [D.translate x s hs]

private theorem ordinary (ls : LevelSumsStatement.{u,v,w,k,r,i}) (wr : WeylRegroupingStatement.{u,v})
    (er : EndoscopicRegroupingStatement.{u,v,w}) : Ordinary.{u,v,w,i,r,k,p,q,o} := by
  intro F _ _ Z _ _ V _ _ _ _ _ K H _ _ U J A fU W _ L P _ ψ σ a X T f hs ha h
    O _ H₀ E U' iota value e₀ s m he hi hv I sign c D B
  have hc : (H₀.index : ℂ) / (1 : ℕ) / Fintype.card I = (c : ℂ) := by
    change (H₀.index : ℂ) / (1 : ℕ) / Fintype.card I =
      (↑(↑(classicalConstant H₀ I) : ℝ) : ℂ)
    simp [classicalConstant, Nat.card_eq_fintype_card, div_eq_mul_inv]
  constructor
  · rw [spectralEq ls.1 wr D, hc]
  · let _ : Fintype B.L := B.fl
    let _ : Fintype B.Y := B.fy
    rw [← hv, (ls.2 U' iota value B.L B.B h.constants 1 B.ε B.a).2 e₀ he hi m B.stable,
      ellipticEq (I := I) er h.constants_spec.2.1 B, hc]

private theorem twisted (ls : LevelSumsStatement.{u,v,w,k,r,i}) (wr : WeylRegroupingStatement.{u,v})
    (er : EndoscopicRegroupingStatement.{u,v,w}) : Twisted.{u,v,w,i,r,k,p,q,t} := by
  intro F _ _ K _ _ _ A N Z E _ _ V _ _ _ _ _ κ H _ _ W _ _ L a B P C' J φ M C h
    R _ ψ T D sign sp en
  refine ⟨⟨D.weyl, D.reps, D.elliptic, D.op, D.endo, D.value,
    (1 / 2 : ℂ) * ((D.sign : ℤ) : ℂ), D.regular_value, D.elliptic_value, ?_, ?_⟩, rfl, rfl⟩
  · intro f
    obtain ⟨U, fU, d, hf, hcomp, hz, ⟨Y⟩⟩ := sp f
    have hj := (hcomp fU).2.2.2.2.2.1
    dsimp only at hj
    rw [hf, hz, zero_add, spectralEq ls.1 wr Y] at hj
    unfold HeckeParameter.form
    rw [hj]
    simp [sign, mul_assoc]
  · intro f Y hy
    obtain ⟨D'⟩ := en f Y hy
    rw [(ls.2 _ _ _ D'.L D'.B h.constants 2 D'.ε D'.a).1 D'.stable,
      ellipticEq er h.constants_spec.2.1 D']
    simp [sign, mul_assoc]

end LevelComparison

theorem levelComparison : LevelComparisonStatement.{u,v,w,i,r,k,p,q,t,o} := by
  intro ls wr er
  exact ⟨LevelComparison.ordinary ls wr er, LevelComparison.twisted ls wr er⟩

end Langlands.Stabilization.StandardModel

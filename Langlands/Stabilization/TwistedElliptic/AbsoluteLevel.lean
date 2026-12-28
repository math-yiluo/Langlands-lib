import Langlands.Stabilization.Local.WeilAbelianizationProof
import Langlands.ClassFieldTheory.Global.AbsoluteWeilGroup
import Langlands.Stabilization.TwistedElliptic.MarkedArithmetic
import Langlands.Stabilization.TwistedElliptic.PairTateGlobal
import Mathlib.Algebra.AlgebraicCard

/-! # Arithmetic levels for the absolute Weil group -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace WeilTower

universe u

/-- Lift a specified value to a compatible family in a countable inverse system. -/
theorem exists_lift {I : Type*} [SemilatticeSup I] [Countable I]
    (X : I → Type*) (p : ∀ {i j : I}, i ≤ j → X j → X i)
    (hid : ∀ i x, p (le_refl i) x = x)
    (hcomp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k) x, p h (p l x) = p (h.trans l) x)
    (hs : ∀ {i j} (h : i ≤ j), Function.Surjective (p h))
    (i : I) (x : X i) : ∃ z : ∀ j, X j, z i = x ∧ ∀ ⦃j k⦄ (h : j ≤ k), p h (z k) = z j := by
  let : Nonempty I := ⟨i⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  let t : ℕ → I := Nat.rec i (fun n a => a ⊔ f n)
  have step (n : ℕ) : t n ≤ t (n+1) := le_sup_left
  have ht := monotone_nat_of_le_succ step
  have cofinal (j : I) : ∃ n, j ≤ t n := by
    obtain ⟨n,rfl⟩ := hf j
    exact ⟨n+1, le_sup_right⟩
  let v : ∀ n, X (t n) :=
    Nat.rec (motive := fun n => X (t n)) x (fun n y => (hs (step n) y).choose)
  have compat {n m : ℕ} (h : n ≤ m) : p (ht h) (v m) = v n := by
    induction m, h using Nat.le_induction with
    | base => exact hid _ _
    | succ m hm ih =>
      have hstep : p (step m) (v (m+1)) = v m := (hs (step m) (v m)).choose_spec
      rw [← hcomp (ht hm) (step m), hstep, ih]
  choose a ha using cofinal
  let z (j : I) := p (ha j) (v (a j))
  have value (j : I) {n : ℕ} (h : j ≤ t n) : z j = p h (v n) := by
    unfold z
    rcases le_total (a j) n with h'|h'
    · rw [← compat h', hcomp]
    · rw [← compat h', hcomp]
  refine ⟨z, (value i (n := 0) (le_refl i)).trans (hid _ x), ?_⟩
  intro j k h
  exact (hcomp h (ha k) (v (a k))).trans (value j (h.trans (ha k))).symm

open private countable_layers from Langlands.Stabilization.Local.WeilAbelianizationProof

/-- A finite Galois subfield is determined by a single algebraic element. -/
theorem countable_levels (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] :
    Countable (FiniteGaloisIntermediateField F Ω) :=
  countable_layers F Ω

end WeilTower

namespace MatrixPairing

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {h : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n}
  {U : EndoscopicDatum B b} (P : MatrixPairing A.E.torus A.M.group U)

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology

/-- An arithmetic level above any prescribed finite Galois subfield. -/
def absoluteLevel (hp : P.projection = S.toGalois.toMonoidHom) (K : Level F) :
    P.ArithmeticLevel := by
  let E := (TorusClass.split_both A.E.torus.R.maxTsc.1 A.E.torus.R.torusV K).choose
  have he := (TorusClass.split_both A.E.torus.R.maxTsc.1 A.E.torus.R.torusV K).choose_spec
  refine ⟨E, ClassExtension.representative (arithmeticClasses F E),
    ClassExtension.cohomologyClass_representative _, (S.toLevel E).toMonoidHom,
    ?_, Langlands.Stabilization.Local.WeilAbelianization.level_surjective S E, he.2.1, he.2.2⟩
  intro w
  rw [hp]
  exact (S.restrictNormalHom_toGalois E w).symm

theorem le_absoluteLevel (hp : P.projection = S.toGalois.toMonoidHom) (K : Level F) :
    K ≤ (P.absoluteLevel S hp K).E :=
  (TorusClass.split_both A.E.torus.R.maxTsc.1 A.E.torus.R.torusV K).choose_spec.1

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic

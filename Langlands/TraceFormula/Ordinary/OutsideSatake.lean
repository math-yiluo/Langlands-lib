import Langlands.TraceFormula.Ordinary.OutsideAdjoint
import Langlands.Stabilization.Spectral.AdelicLabelTransfer

/-! # Adjoint Euler products of outside Hecke labels -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral
open Langlands.Stabilization.Local.WeightedCharacters
open Langlands.Endoscopy.Data Langlands.LocalFactor

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

theorem HasEulerProduct.congr_blocks {I : Type*} {B C : I → EulerBlock} {A : Set I} {L : ℂ → ℂ}
    (hp : HasEulerProduct A B L) (he : Set.EqOn B C A) : HasEulerProduct A C L := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, fun s hs => ⟨(ha s hs).1.congr_fun fun v => ?_, (ha s hs).2⟩⟩
  by_cases hv : v ∈ A
  · simp [hv, he hv]
  · simp [hv]

theorem hasEulerProduct_subtype {I : Type*} (A : Set I) (B : I → EulerBlock) (L : ℂ → ℂ) :
    HasEulerProduct Set.univ (fun v : A => B v.val) L ↔ HasEulerProduct A B L := by
  unfold HasEulerProduct
  refine exists_congr fun a => forall_congr' fun s => forall_congr' fun _ => and_congr_left' ?_
  rw [Set.mulIndicator_univ, ← hasProd_subtype_iff_mulIndicator]
  rfl

namespace Satake

variable {M : TwistedMatrixLGroup UnramifiedWeil}

/-- The Euler denominator descends through the dual group's conjugation action. -/
def polynomial (D : AdjointTest M) (c : FrobeniusClass M.toMatrixLGroup) : Polynomial ℂ :=
  Quotient.lift (fun x : FrobeniusLift M.toMatrixLGroup =>
    eulerPolynomial (Adjoint.action D x.val x.property.1)) (by
      rintro x y ⟨u, hu⟩
      exact Adjoint.polynomial_congr D x.property.1 y.property.1 u hu) c

theorem polynomial_zero (D : AdjointTest M) (c : FrobeniusClass M.toMatrixLGroup) :
    (polynomial D c).eval 0 = 1 := by
  induction c using Quotient.inductionOn with
  | _ x => exact eulerPolynomial_eval_zero (Adjoint.action D x.val x.property.1)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)}

/-- One adjoint weight in the local matrix realizations outside the bad set.
The common scale is the coefficient of the imaginary twist in the root coordinate. -/
structure Weight (U : HeckeSpectrum F G) where
  test : ∀ v ∉ U.bad, AdjointTest (U.L v)
  scale : ℝ
  nonzero : scale ≠ 0

variable (D : Weight U) (p : U.Family V)

/-- The polynomial at an omitted place is set to one. -/
def denominator (v : FinitePlace F) : Polynomial ℂ :=
  if h : v ∈ V then 1 else polynomial (D.test v (fun hb => h (p.good hb))) (p.value v h)

def block (v : FinitePlace F) : EulerBlock where
  q := Ideal.absNorm v.asIdeal
  hq := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  scale := D.scale
  hs := D.nonzero
  poly := denominator D p v
  h0 := by
    unfold denominator
    split
    · exact Polynomial.eval_one
    · exact polynomial_zero _ _

theorem block_poly {v : FinitePlace F} (hv : v ∉ V) :
    (block D p v).poly = polynomial (D.test v (fun hb => hv (p.good hb))) (p.value v hv) := by
  simp only [block, denominator, dite_eq_right hv]

theorem block_restrict (h : V ⊆ T) {v : FinitePlace F} (hv : v ∉ T) :
    block D (p.restrict h) v = block D p v := by
  unfold block denominator
  simp only [dite_eq_right hv, dite_eq_right (show v ∉ V from fun hv' => hv (h hv'))]
  rfl

section Character
variable [IsAffine G.X.left] {K : AdelicLevels F G}

/-- Equality on the single-place insertions determines the class at that place. -/
theorem class_eq_of_localValue {p : U.Family V} {q : U.Family T}
    {c : K.Character V} {d : K.Character T} (hp : AdelicLevels.Realizes c p)
    (hq : AdelicLevels.Realizes d q) {v : FinitePlace F} (hv : v ∉ V) (ht : v ∉ T)
    (he : ∀ x, AdelicLevels.localValue c v x = AdelicLevels.localValue d v x) :
    p.value v hv = q.value v ht := by
  apply U.separates v (fun hb => hv (p.good hb))
  funext x
  rw [← hp.single v hv, ← hq.single v ht, he]

theorem family_eq_of_localValue {p : U.Family V} {q : U.Family T}
    {c : K.Character V} {d : K.Character T} (hp : AdelicLevels.Realizes c p)
    (hq : AdelicLevels.Realizes d q) (h : V ⊆ T)
    (he : ∀ v ∉ T, ∀ x, AdelicLevels.localValue c v x = AdelicLevels.localValue d v x) :
    p.restrict h = q := by
  have hv : (p.restrict h).value = q.value := funext fun v => funext fun ht =>
    class_eq_of_localValue hp hq (fun hv => ht (h hv)) ht (he v ht)
  generalize p.restrict h = r at hv ⊢
  cases r
  cases q
  simp only [HeckeSpectrum.Family.mk.injEq] at hv ⊢
  exact hv

end Character

/-- The meromorphic partial adjoint product attached to one Satake family. -/
def HasL (L : PartialL) : Prop :=
  L.scale = D.scale ∧ HasEulerProduct (V : Set (FinitePlace F))ᶜ (block D p) L.value

theorem hasL_iff (L : PartialL) : HasL D p L ↔ L.scale = D.scale ∧
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => polynomial (D.test v.val (fun hb => v.property (p.good hb)))
        (p.value v.val v.property)) L.value := by
  have he : (fun v : Outside V => polynomial (D.test v.val (fun hb => v.property (p.good hb)))
        (p.value v.val v.property)) = fun v : Outside V => (block D p v.val).poly :=
    funext fun v => (block_poly D p v.property).symm
  rw [he, hasPartialL_iff (B := fun v : Outside V => block D p v.val) (fun _ => rfl),
    and_iff_right L.mero]
  exact and_congr_right' (hasEulerProduct_subtype (V : Set (FinitePlace F))ᶜ (block D p) L.value).symm

variable {D p} {L : PartialL}

omit [NumberField F] in
theorem outside_diff (h : V ⊆ T) :
    (V : Set (FinitePlace F))ᶜ \ ((T \ V : Finset _) : Set _) = (T : Set (FinitePlace F))ᶜ := by
  ext v
  simp only [Set.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff]
  exact ⟨fun hh ht => hh.2 ⟨ht, hh.1⟩, fun ht =>
    ⟨fun hv => ht (h hv), fun hh => ht hh.1⟩⟩

/-- The partial L-function after enlarging `V` can be formed by deleting
precisely the factors on the difference. -/
theorem HasL.restrict (hp : HasL D p L) (h : V ⊆ T) :
    HasL D (p.restrict h) (L.deplete (T \ V) (block D p)) := by
  have hT : ((T \ V : Finset _) : Set _) ⊆ (V : Set (FinitePlace F))ᶜ :=
    fun _ hv => (Finset.mem_sdiff.mp hv).2
  have he := hp.2.deplete hT
  rw [outside_diff h] at he
  exact ⟨hp.1, he.congr_blocks fun _ hv => (block_restrict D p h hv).symm⟩

theorem HasL.of_restriction (h : V ⊆ T) (hp : HasL D (p.restrict h) L) :
    HasEulerProduct ((V : Set (FinitePlace F))ᶜ \ ((T \ V : Finset _) : Set _))
      (block D p) L.value := by
  rw [outside_diff h]
  exact hp.2.congr_blocks fun _ hv => block_restrict D p h hv

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios

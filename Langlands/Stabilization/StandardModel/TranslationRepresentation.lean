import Langlands.Stabilization.StandardModel.CosetSeparation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The finite-dimensional space of translates of finitely many regular functions. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TranslationRepresentation

open Endoscopy.Parameter MvPolynomial LaurentImage

variable {n : ℕ} (G : Subgroup (ComplexGL n)) (E : Finset (Equations n))

def regular : Submodule ℂ (G → ℂ) where
  carrier := {f | MatrixRegular G f}
  zero_mem' := ⟨0,fun _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => (map_add _ _ _).trans (congrArg₂ (· + ·) (hp x) (hq x))⟩
  smul_mem' := by
    rintro a f ⟨p,hp⟩
    refine ⟨C a * p,fun x => ?_⟩
    rw [map_mul,eval_C,hp]
    rfl

def generator (p : Equations n) (y x : G) := eval (matrixCoords (x.val*y.val)) p

def space := Submodule.span ℂ {f : G → ℂ | ∃ p ∈ E, ∃ y : G, generator G p y = f}

instance finite : Module.Finite ℂ (space G E) := by
  apply Module.Finite.of_fg
  let W (p) := Submodule.span ℂ (Set.range (generator G p))
  have h (p) (_ : p ∈ E) : (W p).FG := by
    obtain ⟨I,hI,a,b,h⟩ := PolynomialDensity.separated G p
    exact TorusAverage.finite_span (generator G p) b a fun x y =>
      (h y x).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  apply (Submodule.fg_biSup E W h).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,y,rfl⟩
  exact (le_iSup₂ (f := fun p (_ : p ∈ E) => W p) p hp) (Submodule.subset_span ⟨y,rfl⟩)

theorem stable (g : G) {f : G → ℂ} (hf : f ∈ space G E) : (fun x => f (x*g)) ∈ space G E := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨p,hp,y,rfl⟩ := h
    refine Submodule.subset_span ⟨p,hp,g*y,?_⟩
    funext x
    simp only [generator,Subgroup.coe_mul,mul_assoc]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul a _ _ h => exact Submodule.smul_mem _ a h

def action : G →* Module.End ℂ (space G E) where
  toFun g := {
    toFun := fun f => ⟨_,stable G E g f.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

theorem evaluations (x : G) {f : G → ℂ} (hf : f ∈ space G E) :
    (fun g => f (x*g)) ∈ regular G := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨p,_,y,rfl⟩ := h
    obtain ⟨q,hq⟩ := matrixCoords_translate x.val y.val p
    exact ⟨q,fun g => hq g.val⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul a _ _ h => exact Submodule.smul_mem _ a h

theorem coefficients (f : space G E) (ℓ : Module.Dual ℂ (space G E)) :
    (fun g => ℓ (action G E g f)) ∈ regular G := by
  let ev (x : G) : Module.Dual ℂ (space G E) := (LinearMap.proj x).comp (space G E).subtype
  let W := Submodule.span ℂ (Set.range ev)
  have h : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    exact Subtype.ext (funext fun x => (Submodule.mem_dualCoannihilator v).mp hv
      (ev x) (Submodule.subset_span ⟨x,rfl⟩))
  have hh : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),h,Submodule.dualAnnihilator_bot]
  have hm : ℓ ∈ W := hh.symm ▸ (Submodule.mem_top : ℓ ∈ ⊤)
  induction hm using Submodule.span_induction with
  | mem ℓ h =>
    obtain ⟨x,rfl⟩ := h
    exact evaluations G E x f.property
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul a _ _ h => exact Submodule.smul_mem _ a h

theorem kernel {K : Subgroup (ComplexGL n)}
    (hz : ∀ z ∈ K, ∀ g ∈ G, g*z = z*g)
    (hi : ∀ p ∈ E, CosetSeparation.Invariant K p)
    (he : ∀ g, g ∈ K ↔ ∀ p ∈ E, eval (matrixCoords g) p = 0)
    (g : G) : action G E g = 1 ↔ g.val ∈ K := by
  constructor
  · intro h
    apply (he _).mpr
    intro p hp
    let f : space G E := ⟨generator G p 1,Submodule.subset_span ⟨p,hp,1,rfl⟩⟩
    have hx : generator G p 1 (1*g) = generator G p 1 1 :=
      congrArg (fun a : Module.End ℂ (space G E) => (a f).val 1) h
    simpa only [one_mul,generator,Subgroup.coe_one,mul_one] using
      hx.trans (by simpa only [generator,Subgroup.coe_one,mul_one] using (he 1).mp K.one_mem p hp)
  · intro hg
    apply LinearMap.ext
    rintro ⟨f,hf⟩
    refine Subtype.ext (funext fun x => ?_)
    change f (x*g) = f x
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨p,hp,y,rfl⟩ := h
      simp only [generator,Subgroup.coe_mul,hz _ hg _ x.property,mul_assoc]
      exact hi p hp _ hg _
    | zero => rfl
    | add _ _ _ _ h k => exact congrArg₂ (· + ·) h k
    | smul a _ _ h => exact congrArg (a • ·) h

theorem matrix :
    ∃ (m : ℕ) (ρ : G →* ComplexGL m), (∀ i j, MatrixRegular G (fun g => (ρ g).val i j)) ∧
      ∀ g, ρ g = 1 ↔ action G E g = 1 := by
  let B := Module.finBasis ℂ (space G E)
  let A := LinearMap.toMatrixAlgEquiv B
  let ρ := (A.toMonoidHom.comp (action G E)).toHomUnits
  refine ⟨_,ρ,?_,?_⟩
  · intro i j
    change MatrixRegular G (fun g => LinearMap.toMatrixAlgEquiv B (action G E g) i j)
    simp only [LinearMap.toMatrixAlgEquiv_apply]
    exact coefficients G E (B j) (B.coord i)
  · intro g
    rw [← Units.val_inj]
    change A (action G E g) = 1 ↔ _
    rw [← map_one A,A.injective.eq_iff]

end Langlands.Stabilization.StandardModel.TranslationRepresentation

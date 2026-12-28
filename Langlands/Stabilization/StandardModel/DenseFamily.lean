import Langlands.Stabilization.StandardModel.MatrixSpecialization

/-! Two dense matrix families specialize to a common matrix. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.MatrixSpecialization

open Endoscopy.Parameter Coefficient TangentExp MvPolynomial

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {I J : Type}

def equations (G : Subgroup (ComplexGL n)) : Ideal (Pol n) :=
  vanishingIdeal ℂ (Set.range fun x : G => vec x.val.val)

theorem mem_equations {p : Pol n} :
    p ∈ equations G ↔ ∀ x ∈ G, eval (vec x.val) p = 0 := by
  rw [equations,mem_vanishingIdeal_iff]
  constructor
  · exact fun h x hx => h _ ⟨⟨x,hx⟩,rfl⟩
  · rintro h _ ⟨x,rfl⟩
    exact h x x.property

theorem prime (hc : neutral G = G) : (equations G).IsPrime := by
  have : PreconnectedSpace G := hc ▸ NeutralBaire.preconnected G
  constructor
  · intro he
    have h : (1 : Pol n) ∈ equations G := by rw [he]; trivial
    exact one_ne_zero ((map_one _).symm.trans (mem_equations.mp h 1 G.one_mem))
  intro p q hp
  by_cases h : p ∈ equations G
  · exact Or.inl h
  right
  rw [mem_equations] at h ⊢
  push Not at h
  obtain ⟨x,hx,hp'⟩ := h
  let r (p : Pol n) := rename (Prod.mk true) p
  have hr (p : Pol n) (g : G) : eval (matrixCoords g.val) (r p) = eval (vec g.val.val) p := by
    unfold r
    rw [eval_rename]
    rfl
  have hd := PolynomialDensity.dense_eval (G := G) (r p) ⟨⟨x,hx⟩,by rw [hr]; exact hp'⟩
  have hs : {g : G | eval (matrixCoords g.val) (r p) ≠ 0} ⊆
      {g : G | eval (matrixCoords g.val) (r q) = 0} := by
    intro g hg
    have e := mem_equations.mp hp g g.property
    rw [map_mul,← hr p g,← hr q g] at e
    exact (mul_eq_zero.mp e).resolve_left hg
  intro g hg
  have e := closure_minimal hs (isClosed_eq (NeutralBaire.continuous (r q)) continuous_const)
    (hd ⟨g,hg⟩)
  exact (hr q ⟨g,hg⟩).symm.trans e

structure Family (G : Subgroup (ComplexGL n)) (I : Type) where
  ring : Subalgebra ℂ (I → ℂ)
  finite : Algebra.FiniteType ℂ ring
  f : I → ComplexGL n
  mem : ∀ i, f i ∈ G
  entry : ∀ i j, (fun k => (f k).val i j) ∈ ring
  dense : ∀ p : Pol n, (∀ i, eval (vec (f i).val) p = 0) → ∀ g ∈ G, eval (vec g.val) p = 0

namespace Family

variable (F : Family G I)

def coord (ij : Fin n × Fin n) : F.ring := ⟨_,F.entry ij.1 ij.2⟩

theorem apply_poly (p : Pol n) (k : I) :
    (aeval F.coord p).val k = eval (vec (F.f k).val) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,eval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,← hp,← hq]; rfl
  | mul_X p i hp => rw [map_mul,map_mul,aeval_X,eval_X,← hp]; rfl

theorem vanishes (p : Pol n) (h : p ∈ equations G) : aeval F.coord p = 0 :=
  Subtype.ext (funext fun k => (F.apply_poly p k).trans (mem_equations.mp h _ (F.mem k)))

def lift : (Pol n ⧸ equations G) →ₐ[ℂ] F.ring :=
  Ideal.Quotient.liftₐ _ (aeval F.coord) F.vanishes

theorem injective : Function.Injective F.lift := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change aeval F.coord p = 0 at ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_equations.mpr
  exact F.dense p fun i => by rw [← F.apply_poly, ha]; rfl

theorem common (H : Family G J) (hc : neutral G = G) :
    ∃ (φ : F.ring →ₐ[ℂ] ℂ) (ψ : H.ring →ₐ[ℂ] ℂ), ∀ i, φ (F.coord i) = ψ (H.coord i) := by
  let _ := F.finite
  let _ := H.finite
  let _ := prime hc
  obtain ⟨φ,ψ,h⟩ := CommonSpecialization.overlap _ _ F.injective H.injective
  refine ⟨φ,ψ,fun i => ?_⟩
  have e := h (Ideal.Quotient.mk (equations G) (X i))
  change φ (aeval F.coord (X i)) = ψ (aeval H.coord (X i)) at e
  rwa [aeval_X,aeval_X] at e

end Family

end Langlands.Stabilization.StandardModel.MatrixSpecialization

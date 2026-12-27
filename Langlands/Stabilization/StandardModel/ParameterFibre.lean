import Langlands.Stabilization.StandardModel.UnitaryIrreducible

/-! # The parameter fibre product and distinct tensor factors -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.ClassicalReflection UnitaryPairs UnitaryIrreducible Representation

universe u v w
namespace ParameterFibre

variable {W : Type u} [Group W] {K : Type v} {L : K → Type w} [∀ k, Group (L k)]
  (p : ∀ k, L k →* W)

/-- The fibre product, retaining the common projection even for an empty family. -/
def fibre : Subgroup (W × (∀ k, L k)) where
  carrier := {x | ∀ k, p k (x.2 k) = x.1}
  one_mem' k := map_one (p k)
  mul_mem' {_ _} hx hy k := (map_mul (p k) _ _).trans (congrArg₂ (· * ·) (hx k) (hy k))
  inv_mem' {_} hx k := (map_inv (p k) _).trans (congrArg Inv.inv (hx k))

def base : fibre p →* W := (MonoidHom.fst _ _).comp (fibre p).subtype

def factor (k : K) : fibre p →* L k where
  toFun x := x.val.2 k
  map_one' := rfl
  map_mul' _ _ := rfl

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {i j : K}

/-- Standard action of two different factors in the ordinary case. -/
def rectangle (A : L i →* (Sq I)ˣ) (B : L j →* (Sq J)ˣ) :
    Representation ℂ (fibre p) (Mat I J) where
  toFun x :=
    { toFun := fun X => (A (factor p i x)).val * X * (B (factor p j x)).valᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  map_one' := by ext X k l; simp
  map_mul' x y := by
    apply LinearMap.ext
    intro X
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The dual group of one factor covers GL or a full symplectic group. -/
def Full (A : L i →* (Sq I)ˣ) : Prop :=
  (∀ D, ∃ x ∈ (p i).ker, A x = D) ∨
  ∃ P : (Sq I)ˣ, P.valᵀ = -P.val ∧
    ∀ D : (Sq I)ˣ, D.valᵀ * P.val * D.val = P.val → ∃ x ∈ (p i).ker, A x = D

/-- Pull a unitary block from the component L-group to the fibre product. -/
def pull (E : Subgroup W) (a : Block (E.comap (p i)) I) : Block (E.comap (base p)) I where
  g x := a.g (factor p i x)
  u x := a.u (factor p i x)
  one := by rw [map_one]; exact a.one
  inside x hx y := by
    rw [map_mul]
    apply a.inside
    change p i (factor p i x) ∈ E
    rw [show p i (factor p i x) = base p x from x.property i]
    exact hx
  outside x hx y := by
    rw [map_mul]
    apply a.outside
    change p i (factor p i x) ∉ E
    rw [show p i (factor p i x) = base p x from x.property i]
    exact hx

/-- The inducing representation, together with its identification on both rectangles. -/
def Induced {G : Type*} [Group G] {H : Subgroup G} (a : Block H I) (b : Block H J)
    (t : G) (δ : ℂ) : Prop :=
  ∃ ρ : Representation ℂ H (Mat I J),
    (∀ (h : H) (X : Mat I J), ρ h X = (a.g h.val).val * X * (b.g (t*h.val*t⁻¹)).valᵀ) ∧
    (coind H.subtype ρ).IsIrreducible ∧
    ∃ e : Pair I J ≃ₗ[ℂ] ↥(coindV H.subtype ρ),
      ∀ x Y, e (act a b δ x Y) = coind H.subtype ρ x (e Y)

end ParameterFibre
open ParameterFibre

/-- Simultaneous lifting and irreducibility on the parameter group. -/
def ParameterFibreStatement : Prop :=
  ∀ {W : Type u} [Group W] {K : Type v} {L : K → Type w} [∀ k, Group (L k)]
    (p : ∀ k, L k →* W), (∀ k, Function.Surjective (p k)) →
    Function.Surjective (base p) ∧ (∀ i, Function.Surjective (factor p i)) ∧
    (∀ i j, i ≠ j → ∀ (x : L i) (y : L j), p i x = p j y →
      ∃ z, factor p i z = x ∧ factor p j z = y) ∧
    ∀ i j, i ≠ j → ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      [Nonempty I] [Nonempty J],
      (∀ (A : L i →* (Sq I)ˣ) (B : L j →* (Sq J)ˣ), Full p A →
        (∀ U, MixedIrreducible.Stable B U → U = ⊥ ∨ U = ⊤) →
        (rectangle p A B).IsIrreducible) ∧
      ∀ E : Subgroup W, E.index = 2 → (E.comap (base p)).index = 2 ∧
        ∀ (a : Block (E.comap (p i)) I) (b : Block (E.comap (p j)) J), Paired a → Paired b →
        (∀ D, ∃ x ∈ (p i).ker, a.g x = D) → (∀ D, ∃ y ∈ (p j).ker, b.g y = D) →
        ∀ t, base p t ∉ E → ∀ δ : ℂ, δ * δ = 1 → Induced (pull p E a) (pull p E b) t δ

end Langlands.Stabilization.StandardModel

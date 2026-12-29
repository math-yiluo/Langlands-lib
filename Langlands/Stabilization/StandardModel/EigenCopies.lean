import Langlands.Stabilization.StandardModel.TensorMultiplicity
import Langlands.Stabilization.StandardModel.EndoscopicSign

/-! # Simple tensors in the fixed adjoint space -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic ParameterImage EndoscopicSign TensorTypes TensorMultiplicity
universe u v
namespace EigenCopies

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def conj {n : ℕ} (g : ComplexGL n) : Module.End ℂ (Mat n) where
  toFun X := g.val * X * (g⁻¹).val
  map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {ψ : ParameterImage L P} (A : ψ.AdjointBasis)

abbrev Copies := Σ k, Fin (A.factor k).l

def label (q : Copies A) : Label P :=
  let c := A.factor q.1
  ⟨c.m, c.n, c.mu, c.nu, c.simpleMu, c.simpleNu⟩

def plain (x : Coords (label A)) : Mat L.n := A.vec x.1.1 (x.1.2, x.2)

/-- The span of the given tangent basis. -/
def space : Submodule ℂ (Mat L.n) := Submodule.span ℂ (Set.range (plain A))

def fixedSpace (s : ψ.centralizer) : Submodule ℂ (Mat L.n) :=
  space A ⊓ LinearMap.ker (conj s.val - LinearMap.id)

variable {s : ψ.centralizer} (D : ∀ k, Spectrum ((A.factor k).lam s))

def changed (x : Coords (label A)) : Mat L.n :=
  ∑ i, (D x.1.1).basis.val i x.1.2 • A.vec x.1.1 (i,x.2)

abbrev Fixed := {q : Copies A // (D q.1).d q.2 = 1}

abbrev restricted (q : Fixed A D) := label A q.val

def fixed (x : Coords (restricted A D)) : Mat L.n := changed A D ⟨x.1.val,x.2⟩

/-- The parameter action on a family of vectors in the ambient matrix space. -/
def Formula {n : ℕ} {I : Type} (B : I → Label P) (v : Coords B → Mat n)
    (g : P → SL₂ → ComplexGL n) : Prop :=
  ∀ p h i j, conj (g p h) (v ⟨i,j⟩) = ∑ r, (B i).action p h r j • v ⟨i,r⟩

end EigenCopies
open EigenCopies

/-- The fixed Lie algebra has exactly one parameter tensor for each
one-eigenvector of the corresponding multiplicity action. -/
def EigenCopiesStatement : Prop :=
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} (A : ψ.AdjointBasis),
    let g := fun p h => ψ.matrix (p,h)
    LinearIndependent ℂ (plain A) ∧ Formula (label A) (plain A) g ∧
    ∀ {s : ψ.centralizer} (D : ∀ k, Spectrum ((A.factor k).lam s)),
      LinearIndependent ℂ (changed A D) ∧
      (∀ x, conj s.val (changed A D x) = (D x.1.1).d x.1.2 • changed A D x) ∧
      LinearIndependent ℂ (fixed A D) ∧
      Submodule.span ℂ (Set.range (fixed A D)) = fixedSpace A s ∧
      Formula (restricted A D) (fixed A D) g

end Langlands.Stabilization.StandardModel

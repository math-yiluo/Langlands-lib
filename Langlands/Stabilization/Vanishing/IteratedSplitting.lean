import Langlands.Stabilization.Vanishing.CentreSplitting
import Mathlib.Basic.Complex.Basic

/-! # Iterating the two-block stable splitting formula -/

noncomputable section
open scoped Classical

namespace Langlands.Stabilization.Vanishing

/-- A change of coordinates in the domain and codomain of a diagonal map. -/
def Coordinates {X Y A B : Type} (f : X → Y) (g : A → B) : Prop :=
  ∃ (u : X ≃ A) (v : Y ≃ B), ∀ x, v (f x) = g (u x)

/-- A diagonal map for a partially split tuple. -/
structure PartialDiagonal where
  source : Type
  target : Type
  diag : source → target

/-- One binary step. In product coordinates it leaves the previous factors
alone and applies the two-block quotient map to the remaining factor. -/
structure BinaryStep (A B : PartialDiagonal) where
  E : Type
  [add : AddCommGroup E]
  [mod : Module ℝ E]
  U : Submodule ℝ E
  W : Bool → Submodule ℝ E
  inc : ∀ i, U ≤ W i
  d : ℝ
  index : ℕ
  support : d ≠ 0 → Function.Bijective (splittingDiagonal U W inc)
  rest : Type
  before : A.target ≃ rest × (E ⧸ U)
  after : B.target ≃ rest × (∀ i, E ⧸ W i)
  change : A.source ≃ B.source
  square : ∀ x, after (B.diag (change x)) =
    Prod.map id (splittingDiagonal U W inc) (before (A.diag x))

attribute [instance] BinaryStep.add BinaryStep.mod

/-- The stable coefficient of the pair, with division by the centre index. -/
def BinaryStep.e {A B : PartialDiagonal} (b : BinaryStep A B) : ℂ :=
  (b.d : ℂ) / (b.index : ℂ)

/-- A finite set of partial tuples at each level. A missing edge has zero
coefficient. Only the levels through `depth` enter the expansion. -/
structure SplittingChain where
  depth : ℕ
  I : ℕ → Type
  [finite : ∀ k, Fintype (I k)]
  root : I 0
  space : ∀ k, I k → PartialDiagonal
  initial : Function.Bijective (space 0 root).diag
  edge : ∀ k (i : I k) (j : I (k+1)), Option (BinaryStep (space k i) (space (k+1) j))

attribute [instance] SplittingChain.finite

namespace SplittingChain
variable (C : SplittingChain)

def factor (k : ℕ) (i : C.I k) (j : C.I (k+1)) : ℂ :=
  match C.edge k i j with
  | none => 0
  | some b => b.e

/-- Sum of all path weights ending at a specified partial tuple. -/
def coeff : ∀ k, C.I k → ℂ
  | 0, i => if i = C.root then 1 else 0
  | k+1, j => ∑ i, coeff k i * C.factor k i j

abbrev Last := C.I C.depth
abbrev weight := C.coeff C.depth

/-- One application of stable splitting at each unfinished block. -/
def Recursion (value : ∀ k, C.I k → ℂ) : Prop :=
  ∀ k < C.depth, ∀ i, value k i = ∑ j, C.factor k i j * value (k+1) j

end SplittingChain

/-- Stable splitting iterated to singleton blocks, and its support on
isomorphisms of the full diagonal map. -/
def IteratedSplittingStatement (C : SplittingChain) : Prop :=
  (∀ value, C.Recursion value → value 0 C.root = ∑ i, C.weight i * value C.depth i) ∧
  ∀ i : C.Last, C.weight i ≠ 0 → ∀ {A B : Type} (g : A → B),
    Coordinates (C.space C.depth i).diag g → Function.Bijective g

end Langlands.Stabilization.Vanishing

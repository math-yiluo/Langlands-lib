import Langlands.TraceFormula.TwoFinitePlaceSplit
import Mathlib.Algebra.Group.Graph
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Comparing the adelic groups away from two finite places -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints

universe u

private theorem continuous_of_closed_hom_graph {X Y : Type u}
    [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalGroup X] [IsTopologicalGroup Y]
    [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    (f : X →* Y) (hf : IsClosed (f.graph : Set (X × Y))) : Continuous f := by
  let : SigmaCompactSpace f.graph := hf.sigmaCompactSpace
  let p := (MonoidHom.fst X Y).comp f.graph.subtype
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hpb : Function.Bijective p := by
    constructor
    · intro a b h
      apply Subtype.ext
      exact Prod.ext h ((MonoidHom.mem_graph.mp a.property).symm.trans
        ((congrArg f h).trans (MonoidHom.mem_graph.mp b.property)))
    · exact fun x => ⟨⟨(x, f x), MonoidHom.mem_graph.mpr rfl⟩, rfl⟩
  let e := (Equiv.ofBijective p hpb).toHomeomorphOfContinuousOpen hp
    (p.isOpenMap_of_sigmaCompact hpb.2 hp)
  refine (continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)).congr ?_
  intro x
  have hx : (e.symm x).val.1 = x := e.apply_symm_apply x
  exact ((MonoidHom.mem_graph.mp (e.symm x).property).symm.trans (congrArg f hx))

variable (F : Type u) [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  (p₁ p₂ : FinitePlace F)

local notation "X" => awayTwoFinitePlaces F G p₁ p₂
local notation "Y" => awayTwoFinitePlaces F H p₁ p₂

variable (a : ∀ j : Place F, PlaceGroupPoints F G j →ₜ* PlaceGroupPoints F H j)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] in
/-- A family of local homomorphisms respecting the levels almost everywhere
maps the coordinates of adelic points to adelic families. -/
theorem isAdelicFamily_map_of_levels
    {U : ∀ j : Place F, Subgroup (PlaceGroupPoints F G j)}
    {V : ∀ j : Place F, Subgroup (PlaceGroupPoints F H j)}
    (hV : IsUniformlyIntegral F H V)
    (ha : ∀ᶠ p : FinitePlace F in cofinite,
      ∀ x ∈ U (.inr p), a (.inr p) x ∈ V (.inr p))
    (x : AdelicGroupPoints F G)
    (hx : ∀ᶠ p : FinitePlace F in cofinite, atPlace F G (.inr p) x ∈ U (.inr p)) :
    IsAdelicFamily F H (fun j => a j (atPlace F G j x)) := by
  intro b
  filter_upwards [hV b, ha, hx] with p hp hv h
  exact hp _ (hv _ h)

variable (ha : ∀ x : awayTwoFinitePlaces F G p₁ p₂,
  IsAdelicFamily F H (fun j => a j (atPlace F G j x)))

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private def awayMap : X →* Y where
  toFun x := ⟨glue F H (fun j => a j (atPlace F G j x)) (ha x), by
    refine (mem_awayTwoFinitePlaces F H p₁ p₂ _).mpr ⟨?_, ?_⟩
    · rw [atPlace_glue, (mem_awayTwoFinitePlaces F G p₁ p₂ x).mp x.property |>.1, map_one]
    · rw [atPlace_glue, (mem_awayTwoFinitePlaces F G p₁ p₂ x).mp x.property |>.2, map_one]⟩
  map_one' := by
    apply Subtype.ext
    apply ext_atPlace F H
    intro j
    change atPlace F H j (glue F H _ (ha 1)) = atPlace F H j 1
    rw [atPlace_glue]
    change a j (atPlace F G j 1) = atPlace F H j 1
    simp only [map_one]
  map_mul' x y := by
    apply Subtype.ext
    apply ext_atPlace F H
    intro j
    change atPlace F H j (glue F H _ (ha (x * y))) =
      atPlace F H j (glue F H _ (ha x) * glue F H _ (ha y))
    rw [map_mul, atPlace_glue, atPlace_glue, atPlace_glue]
    change a j (atPlace F G j ((x : AdelicGroupPoints F G) * y)) =
      a j (atPlace F G j x) * a j (atPlace F G j y)
    rw [map_mul, map_mul]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem atPlace_awayMap (j : Place F) (x : X) :
    atPlace F H j (awayMap F p₁ p₂ a ha x) = a j (atPlace F G j x) :=
  atPlace_glue F H _ (ha x) j

private theorem continuous_awayMap : Continuous (awayMap F p₁ p₂ a ha) := by
  apply continuous_of_closed_hom_graph
  have hgraph : ((awayMap F p₁ p₂ a ha).graph : Set (X × Y)) =
      ⋂ j : Place F,
        {z | a j (atPlace F G j z.1) = atPlace F H j z.2} := by
    ext z
    change awayMap F p₁ p₂ a ha z.1 = z.2 ↔ _
    rw [Set.mem_iInter]
    constructor
    · intro hz j
      change a j (atPlace F G j z.1) = atPlace F H j z.2
      rw [← atPlace_awayMap F p₁ p₂ a ha j, hz]
    · intro hz
      apply Subtype.ext
      apply ext_atPlace F H
      intro j
      rw [atPlace_awayMap F p₁ p₂ a ha j]
      exact hz j
  rw [hgraph]
  exact isClosed_iInter fun j => isClosed_eq
    ((a j).continuous.comp ((atPlace F G j).continuous.comp
      (continuous_subtype_val.comp continuous_fst)))
    ((atPlace F H j).continuous.comp (continuous_subtype_val.comp continuous_snd))

variable (b : ∀ j : Place F, PlaceGroupPoints F H j →ₜ* PlaceGroupPoints F G j)
  (hb : ∀ y : awayTwoFinitePlaces F H p₁ p₂,
    IsAdelicFamily F G (fun j => b j (atPlace F H j y)))

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem awayMap_leftInverse
    (h : ∀ j : Place F, j ≠ .inr p₁ → j ≠ .inr p₂ → Function.LeftInverse (b j) (a j)) :
    Function.LeftInverse (awayMap F p₁ p₂ b hb) (awayMap F p₁ p₂ a ha) := by
  intro x
  apply Subtype.ext
  apply ext_atPlace F G
  intro j
  rw [atPlace_awayMap F p₁ p₂ b hb j, atPlace_awayMap F p₁ p₂ a ha j]
  by_cases h₁ : j = .inr p₁
  · subst j
    rw [(mem_awayTwoFinitePlaces F G p₁ p₂ x).mp x.property |>.1, map_one, map_one]
  by_cases h₂ : j = .inr p₂
  · subst j
    rw [(mem_awayTwoFinitePlaces F G p₁ p₂ x).mp x.property |>.2, map_one, map_one]
  exact h j h₁ h₂ _

variable
  (hab : ∀ j : Place F, j ≠ .inr p₁ → j ≠ .inr p₂ → Function.LeftInverse (b j) (a j))
  (hba : ∀ j : Place F, j ≠ .inr p₁ → j ≠ .inr p₂ → Function.LeftInverse (a j) (b j))

/-- Local charts away from the two removed places induce a topological group
isomorphism when both maps send adelic families to adelic families. -/
def awayTwoFinitePlaceHomeomorph : X ≃ₜ* Y where
  toFun := awayMap F p₁ p₂ a ha
  invFun := awayMap F p₁ p₂ b hb
  left_inv := awayMap_leftInverse F p₁ p₂ a ha b hb hab
  right_inv := awayMap_leftInverse F p₁ p₂ b hb a ha hba
  map_mul' := map_mul (awayMap F p₁ p₂ a ha)
  continuous_toFun := continuous_awayMap F p₁ p₂ a ha
  continuous_invFun := continuous_awayMap F p₁ p₂ b hb

/-- The away isomorphism has the prescribed coordinate maps. -/
theorem atPlace_awayTwoFinitePlaceHomeomorph (j : Place F) (x : X) :
    atPlace F H j (awayTwoFinitePlaceHomeomorph F p₁ p₂ a ha b hb hab hba x) =
      a j (atPlace F G j x) :=
  atPlace_awayMap F p₁ p₂ a ha j x

end Langlands.TraceFormula

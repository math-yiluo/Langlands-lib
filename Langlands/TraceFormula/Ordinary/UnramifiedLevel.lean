import Langlands.TraceFormula.Ordinary.DiscreteAt
import Langlands.TraceFormula.Ordinary.OutsideLabel
import Langlands.Stabilization.Geometric.CentralCharacterConventionProof

/-! # Building the level from the local hyperspecial choices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.DiscreteSystem

open CentralFibre TwistedDiscrete TwistedDiscrete.CanonicalSelectedTrace

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  RationalTest.torus_affine componentAffineHom

/-- The finite part of the exceptional set, the adelic levels of each component
and unramified torus data outside the exceptional set. -/
structure Unramified (D : DiscreteSystem.{w} G) where
  S : Finset (Langlands.Global.FinitePlace F)
  levels : ∀ i, AdelicLevels F (G.component i).G
  hyperspecial : ∀ i p, p ∉ S → Descent.IsHyperspecial (G := (G.component i).G) p
    ((levels i).L p).toSubgroup
  torus : ∀ p : Langlands.Global.FinitePlace F, Subgroup (PlaceGroupPoints F D.Z.Z.toGrp (.inr p))
  torus_hyperspecial : ∀ p, p ∉ S → Descent.IsHyperspecial (G := D.Z.Z.toGrp) p (torus p)
  trivial : ∀ p, p ∉ S → ∀ z ∈ torus p, D.ζ.atPlace (.inr p) z = 1

namespace Unramified

variable {D : DiscreteSystem.{w} G} (U : D.Unramified)

/-- All the archimedean places and the indicated finite places. -/
def places : Finset (Place F) := Finset.univ.disjSum U.S

/-- The preimage of the component level belongs to the maximal compact of
the torus. The proof uses compactness and commutativity. -/
theorem torus_mem (i : G.Index) (p : Langlands.Global.FinitePlace F) (hp : p ∉ U.S)
    (x : PlaceGroupPoints F D.Z.Z.toGrp (.inr p))
    (hx : affinePointsTarget D.Z.Z.toGrp (D.Z.embed i) (placeCompletion F (.inr p)) x ∈
      (U.levels i).L p) : x ∈ U.torus p := by
  let ψ := affinePointsTarget D.Z.Z.toGrp (D.Z.embed i) (placeCompletion F (.inr p))
  let C := ((U.levels i).L p).toSubgroup.comap ψ
  have : IsClosedImmersion (D.Z.embed i).hom.hom.left := D.Z.closed i
  have he : IsClosedEmbedding ψ :=
    GroupScheme.isClosedEmbedding_affinePointsTarget _ _ _ (D.Z.embed i)
  have hc : IsCompact (C : Set (PlaceGroupPoints F D.Z.Z.toGrp (.inr p))) :=
    he.isCompact_preimage ((U.levels i).compact p)
  have hn : U.torus p ≤ Subgroup.normalizer (C : Set _) := by
    intro a _
    apply Subgroup.mem_normalizer_iff.mpr
    intro b
    have h : a * b = b * a := by
      apply he.injective
      rw [map_mul, map_mul]
      exact (commute_of_mem_center (D.Z.central i _ a) (ψ b)).eq
    rw [h, mul_inv_cancel_right]
  have hm := (U.torus_hyperspecial p hp).maximalCompact
  have ht : IsCompact (U.torus p : Set (PlaceGroupPoints F D.Z.Z.toGrp (.inr p))) := hm.1
  have hs : IsCompact ((U.torus p ⊔ C : Subgroup _) :
      Set (PlaceGroupPoints F D.Z.Z.toGrp (.inr p))) := by
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn]
    exact ht.mul hc
  have hle : C ≤ U.torus p := hm.2 _ hs le_sup_left ▸ le_sup_right
  exact hle (show x ∈ C from hx)

variable (i : G.Index)

/-- Local unramifiedness implies triviality on the full outside adelic product. -/
theorem character_eq_one (z : AdelicGroupPoints F D.Z.Z.toGrp)
    (hz : D.Z.embedAdeles i z ∈ outside (G := (G.component i).G) (U.levels i).L U.S) :
    D.ζ.character z = 1 := by
  have hm : AdelicGroupPoints.map F _ _ (D.Z.embed i) z ∈
      awaySubgroup F (G.component i).G U.places := by
    rw [places, awaySubgroup_eq_awayPoints]
    exact outside_le_awayPoints F (G.component i).G (U.levels i).L U.S hz
  have hlocal (v : Place F) : D.ζ.atPlace v (atPlace F _ v z) = 1 := by
    by_cases hv : v ∈ U.places
    · have h := (mem_awaySubgroup F _ _).mp hm v hv
      rw [atPlace_map] at h
      have : IsClosedImmersion (D.Z.embed i).hom.hom.left := D.Z.closed i
      have h1 : atPlace F _ v z = 1 := by
        apply (GroupScheme.isClosedEmbedding_affinePointsTarget _ _ (placeCompletion F v)
          (D.Z.embed i)).injective
        rw [h, map_one]
      rw [h1, map_one]
    · cases v with
      | inl v => exact (hv (by simp [places])).elim
      | inr p =>
        have hp : p ∉ U.S := by simpa [places] using hv
        apply U.trivial p hp
        apply U.torus_mem i p hp
        rw [← atPlace_map]
        exact hz.2.2 p hp
  have hlim := (D.ζ.character.continuous.tendsto z).comp (tendsto_truncate F D.Z.Z.toGrp z)
  apply (isClosed_singleton (x := (1 : ℂˣ))).mem_of_tendsto hlim
  refine Eventually.of_forall fun s => ?_
  change D.ζ.character (truncate F D.Z.Z.toGrp s z) = 1
  rw [D.ζ.character_truncate]
  exact Finset.prod_eq_one fun v _ => hlocal v

/-- Identify the compact open subgroup of the away factor with the one used
for the spherical labels. -/
private theorem exists_compactOpen :
    ∃ K : Subgroup (awaySubgroup F (G.component i).G U.places),
      IsCompact (K : Set (awaySubgroup F (G.component i).G U.places)) ∧
      IsOpen (K : Set (awaySubgroup F (G.component i).G U.places)) ∧
      K.map (awaySubgroup F (G.component i).G U.places).subtype =
        outside (G := (G.component i).G) (U.levels i).L U.S := by
  rw [places, awaySubgroup_eq_awayPoints]
  exact ⟨((U.levels i).away U.S).subgroup, ((U.levels i).away U.S).isCompact,
    ((U.levels i).away U.S).openSubgroup.isOpen, (U.levels i).away_eq U.S⟩

/-- The component level with its induced outside unit. -/
def test : (D.component i).A.Level where
  V := U.places
  K := (U.exists_compactOpen i).choose
  compact := (U.exists_compactOpen i).choose_spec.1
  isOpen := (U.exists_compactOpen i).choose_spec.2.1
  unramified := by
    intro a ha
    have hz : a.val.val ∈ (D.component i).A.Z := a.property
    obtain ⟨z, he⟩ := (congrArg (fun S : Subgroup _ => a.val.val ∈ S) (D.image i)).mp hz
    have hk : D.Z.embedAdeles i z ∈ outside (G := (G.component i).G) (U.levels i).L U.S := by
      rw [← (U.exists_compactOpen i).choose_spec.2.2]
      exact ⟨a.val, ha, he.symm⟩
    have hza : D.Z.embedAdeles i z ∈ (D.component i).A.Z := he.symm ▸ hz
    have heq : awayInclusion U.places (D.component i).A.Z a = ⟨D.Z.embedAdeles i z, hza⟩ :=
      Subtype.ext he.symm
    rw [heq]
    apply Subtype.ext
    exact (D.character i z hza).trans (congrArg Units.val (U.character_eq_one i z hk))
  split := by
    intro x hx
    rw [D.image] at hx ⊢
    exact ofPlaces_atPlaces_mem_map U.places (D.Z.embed i) hx

/-- A global level with unit extension and spherical labels at the same places. -/
def level : D.Level where
  V := U.places
  arch _ := by simp [places]
  finite := U.S
  finite_spec _ := by simp [places]
  test := U.test
  places _ := rfl
  levels := U.levels
  outside i := (U.exists_compactOpen i).choose_spec.2.2
  hyperspecial := U.hyperspecial
  torus := U.torus
  torus_hyperspecial := U.torus_hyperspecial
  unramified := U.trivial

end Unramified
end Langlands.TraceFormula.Ordinary.DiscreteSystem

import Langlands.TraceFormula.Ordinary.RelativeTwists

/-! # Restriction of the twist parameter along a chain of Levis -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} (B : LeviInputs S)
  {M K N : S.Levi}

theorem between_map (h : M ≤ K) (k : K ≤ N) (x : AdelicGroupPoints F (B.group M).G) :
    map F _ _ (B.between k) (map F _ _ (B.between h) x) = map F _ _ (B.between (h.trans k)) x := by
  have he := congrArg (fun f => map F _ _ f x) (B.between_trans h k)
  simpa only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom,
    Category.assoc] using he

namespace Level

variable {B} (L : B.Level)

/-- The inclusion on the actual product of the local groups. -/
def betweenPlaces (h : M ≤ K) : L.LocalPoints M →ₜ* L.LocalPoints K :=
  (atPlaces F _ (L.atLevi K).V).comp
    ((map F _ _ (B.between h)).comp (ofPlaces F _ (L.atLevi M).V))

theorem ofPlaces_betweenPlaces (h : M ≤ K) (x : L.LocalPoints M) :
    ofPlaces F _ (L.atLevi K).V (L.betweenPlaces h x) =
      map F _ _ (B.between h) (ofPlaces F _ (L.atLevi M).V x) := by
  apply ext_atPlace F _
  intro v
  by_cases hv : v ∈ (L.atLevi K).V
  · exact atPlace_ofPlaces F _ _ ⟨v, hv⟩ _
  · have hv' : v ∉ (L.atLevi M).V := by rwa [L.places M, ← L.places K]
    rw [atPlace_ofPlaces_of_notMem F _ _ hv, atPlace_map,
      atPlace_ofPlaces_of_notMem F _ _ hv', map_one]

theorem betweenPlaces_trans (h : M ≤ K) (k : K ≤ N) (x : L.LocalPoints M) :
    L.betweenPlaces k (L.betweenPlaces h x) = L.betweenPlaces (h.trans k) x := by
  change atPlaces F _ _ (map F _ _ (B.between k) (ofPlaces F _ _ (L.betweenPlaces h x))) = _
  rw [ofPlaces_betweenPlaces, B.between_map]
  rfl

theorem mem_relativeDomain (h : M ≤ K) (x : L.LocalPoints M) :
    x ∈ L.relativeDomain h ↔ L.betweenPlaces h x ∈ L.domain K := by
  change _ ↔ ofPlaces F _ (L.atLevi K).V (L.betweenPlaces h x) ∈
    CentralFibre.domain (B.group K).A.Z
  rw [ofPlaces_betweenPlaces]
  rfl

theorem relativeDomain_mono (h : M ≤ K) (k : K ≤ N) :
    L.relativeDomain h ≤ L.relativeDomain (h.trans k) := by
  intro x hx
  change map F _ _ (B.between (h.trans k)) (ofPlaces F _ _ x) ∈
    CentralFibre.domain (B.group N).A.Z
  rw [← B.between_map h k]
  exact B.between_domain k hx

/-- The intermediate Levi map on the subgroups with ambient height condition. -/
def relativeMap (h : M ≤ K) (k : K ≤ N) :
    L.relativeDomain (h.trans k) →ₜ* L.relativeDomain k where
  toFun x := ⟨L.betweenPlaces h x.val, by
    rw [mem_relativeDomain, betweenPlaces_trans]
    exact (L.mem_relativeDomain _ _).mp x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun := continuous_induced_rng.mpr
    ((L.betweenPlaces h).continuous.comp continuous_subtype_val)

theorem relativeHeights_mono (h : M ≤ K) (k : K ≤ N) :
    L.relativeHeights h ≤ L.relativeHeights (h.trans k) := by
  rintro y ⟨x, rfl⟩
  exact ⟨⟨x.val, L.relativeDomain_mono h k x.property⟩, rfl⟩

/-- The actual height image for the smaller inducing subgroup sits in the
one for the larger ambient group. -/
def relativeHeightsInclusion (h : M ≤ K) (k : K ≤ N) :
    L.relativeHeights h →ₜ* L.relativeHeights (h.trans k) where
  toMonoidHom := Subgroup.inclusion (L.relativeHeights_mono h k)
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val

/-- The projection of the relative parameter is restriction of characters. -/
def restrictTwist (h : M ≤ K) (k : K ≤ N) :
    L.RelativeTwists (h.trans k) →ₜ* L.RelativeTwists h :=
  PontryaginDual.map (L.relativeHeightsInclusion h k)

theorem relativeTwist_restrict (h : M ≤ K) (k : K ≤ N) (ξ : L.RelativeTwists (h.trans k))
    (x : L.relativeDomain h) :
    L.relativeTwist h (L.restrictTwist h k ξ) x =
      L.relativeTwist (h.trans k) ξ (Subgroup.inclusion (L.relativeDomain_mono h k) x) := rfl

theorem restrictTwist_trans {J : S.Levi} (h : M ≤ K) (k : K ≤ N) (j : N ≤ J)
    (ξ : L.RelativeTwists ((h.trans k).trans j)) :
    L.restrictTwist h k (L.restrictTwist (h.trans k) j ξ) = L.restrictTwist h (k.trans j) ξ := rfl

/-- A twist pulled back from the intermediate Levi disappears on the
smaller relative axis. -/
theorem restrictTwist_of_pullback (h : M ≤ K) (k : K ≤ N) (ξ : L.RelativeTwists (h.trans k))
    (ψ : L.RelativeTwists k)
    (he : ∀ x, L.relativeTwist (h.trans k) ξ x = L.relativeTwist k ψ (L.relativeMap h k x)) :
    L.restrictTwist h k ξ = 1 := by
  apply L.relativeTwist_injective
  apply ContinuousMonoidHom.ext
  intro x
  rw [relativeTwist_restrict, he]
  exact L.relativeTwist_trivial k ψ _ ((L.mem_relativeDomain h x.val).mp x.property)

theorem restrictTwist_eq_of_pullback (h : M ≤ K) (k : K ≤ N)
    (ξ ξ' : L.RelativeTwists (h.trans k)) (ψ : L.RelativeTwists k)
    (he : ∀ x, L.relativeTwist (h.trans k) ξ' x =
      L.relativeTwist (h.trans k) ξ x * L.relativeTwist k ψ (L.relativeMap h k x)) :
    L.restrictTwist h k ξ' = L.restrictTwist h k ξ := by
  apply L.relativeTwist_injective
  apply ContinuousMonoidHom.ext
  intro x
  let y := Subgroup.inclusion (L.relativeDomain_mono h k) x
  have ht : L.relativeTwist k ψ (L.relativeMap h k y) = 1 :=
    L.relativeTwist_trivial k ψ (L.relativeMap h k y) ((L.mem_relativeDomain h x.val).mp x.property)
  exact (he y).trans ((congrArg (L.relativeTwist (h.trans k) ξ y * ·) ht).trans (mul_one _))

end Level
end Langlands.TraceFormula.Ordinary.LeviInputs

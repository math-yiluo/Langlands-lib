import Langlands.TraceFormula.Ordinary.InvariantCharacter
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Imaginary twists on the relative height subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.LeviInputs

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} (B : LeviInputs S)
  {M N : S.Levi}

/-- The inclusion of the represented Levi groups. -/
def between (h : M ≤ N) : (B.group M).G ⟶ (B.group N).G :=
  (B.represents N).factorHom (B.inclusion M) (by rw [(B.represents M).2]; exact h)

theorem between_comp (h : M ≤ N) : B.between h ≫ B.inclusion N = B.inclusion M :=
  (B.represents N).factorHom_comp _ _

@[simp] theorem between_self (M : S.Levi) : B.between (le_refl M) = 𝟙 _ := by
  apply (B.represents M).hom_ext
  rw [between_comp, Category.id_comp]

theorem between_trans {K : S.Levi} (h : M ≤ N) (k : N ≤ K) :
    B.between h ≫ B.between k = B.between (h.trans k) := by
  apply (B.represents K).hom_ext
  rw [Category.assoc, between_comp, between_comp, between_comp]

open AdelicGroupPoints

theorem between_inclusion (h : M ≤ N) (x : AdelicGroupPoints F (B.group M).G) :
    map F _ _ (B.inclusion N) (map F _ _ (B.between h) x) = map F _ _ (B.inclusion M) x := by
  have he := congrArg (fun f => map F _ _ f x) (B.between_comp h)
  simpa only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom,
    Category.assoc] using he

theorem between_centre (h : M ≤ N) (z : (B.group M).A.Z) :
    map F _ _ (B.between h) z.val = ((B.centre N).symm (B.centre M z)).val := by
  apply (B.represents N).1.right_cancellation
  change map F _ _ (B.inclusion N) (map F _ _ (B.between h) z.val) =
    map F _ _ (B.inclusion N) ((B.centre N).symm (B.centre M z)).val
  rw [between_inclusion, ← B.centre_map, ← B.centre_map, MulEquiv.apply_symm_apply]

theorem between_domain (h : M ≤ N) {x : AdelicGroupPoints F (B.group M).G}
    (hx : x ∈ CentralFibre.domain (B.group M).A.Z) :
    map F _ _ (B.between h) x ∈ CentralFibre.domain (B.group N).A.Z := by
  obtain ⟨z, hz⟩ := (CentralFibre.mem_domain _ _).mp hx
  apply (CentralFibre.mem_domain _ _).mpr
  refine ⟨(B.centre N).symm (B.centre M z), ?_⟩
  rw [← B.between_centre h z, ← map_mul]
  exact map_normOneSubgroup_le F _ _ (B.between h) ⟨_, hz, rfl⟩

namespace Level

open WeightedFourier

variable {B} (L : B.Level)

abbrev LocalPoints (M : S.Levi) := PlacesPoints F (B.group M).G (L.atLevi M).V

/-- The subgroup of `M_V` on which induction to `N_V^Z` starts. -/
def relativeDomain (h : M ≤ N) : Subgroup (L.LocalPoints M) :=
  (CentralFibre.domain (B.group N).A.Z).comap
    ((map F _ _ (B.between h)).toMonoidHom.comp (ofPlaces F _ (L.atLevi M).V).toMonoidHom)

theorem le_relativeDomain (h : M ≤ N) : L.domain M ≤ L.relativeDomain h := by
  intro x hx
  exact B.between_domain h (x := ofPlaces F _ (L.atLevi M).V x) hx

@[simp] theorem relativeDomain_self (M : S.Levi) : L.relativeDomain (le_refl M) = L.domain M := by
  refine le_antisymm ?_ (L.le_relativeDomain _)
  intro x hx
  change map F _ _ (B.between (le_refl M)) (ofPlaces F _ (L.atLevi M).V x) ∈
    CentralFibre.domain (B.group M).A.Z at hx
  rw [between_self] at hx
  have hid (y : AdelicGroupPoints F (B.group M).G) : map F _ _ (𝟙 (B.group M).G) y = y := by
    simp only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]
  rw [hid] at hx
  exact hx

/-- The height in the smaller group, taken modulo the allowed central heights. -/
def reducedHeight (M : S.Levi) : L.LocalPoints M →* ModCentre (L.height M) (L.domain M) :=
  (QuotientGroup.mk' _).comp (L.height M).rangeRestrict

theorem continuous_reducedHeight (M : S.Levi) : Continuous (L.reducedHeight M) :=
  QuotientGroup.continuous_mk.comp (continuous_induced_rng.mpr (continuous_placesHeight F _ _))

theorem reducedHeight_eq_one {x : L.LocalPoints M} : L.reducedHeight M x = 1 ↔ x ∈ L.domain M := by
  rw [reducedHeight, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  change (∃ y, y ∈ L.domain M ∧ L.height M y = L.height M x) ↔ _
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  change L.height M x ∈ (B.group M).A.Z.map (characterLogHom F _).toMonoidHom
  rw [← he]
  exact hy

/-- Height image of `M_V ∩ N_V^Z` modulo the central heights. -/
abbrev relativeHeights (h : M ≤ N) := ((L.reducedHeight M).comp (L.relativeDomain h).subtype).range

/-- Imaginary parameters for (3.11), as characters of the relative height image. -/
abbrev RelativeTwists (h : M ≤ N) := PontryaginDual (L.relativeHeights h)

instance relativeMeasurable (h : M ≤ N) : MeasurableSpace (L.RelativeTwists h) := borel _
instance relativeBorel (h : M ≤ N) : BorelSpace (L.RelativeTwists h) := ⟨rfl⟩

def relativeHeight (h : M ≤ N) : L.relativeDomain h →* L.relativeHeights h :=
  ((L.reducedHeight M).comp (L.relativeDomain h).subtype).rangeRestrict

theorem relativeHeight_surjective (h : M ≤ N) : Function.Surjective (L.relativeHeight h) :=
  MonoidHom.rangeRestrict_surjective _

/-- Unitary character of the inducing subgroup with parameter `ξ`. -/
def relativeTwist (h : M ≤ N) (ξ : L.RelativeTwists h) : L.relativeDomain h →ₜ* Circle where
  toMonoidHom := ξ.toMonoidHom.comp (L.relativeHeight h)
  continuous_toFun := ξ.continuous.comp (continuous_induced_rng.mpr
    ((L.continuous_reducedHeight M).comp continuous_subtype_val))

theorem relativeTwist_trivial (h : M ≤ N) (ξ : L.RelativeTwists h) (x : L.relativeDomain h)
    (hx : x.val ∈ L.domain M) : L.relativeTwist h ξ x = 1 := by
  have he : L.relativeHeight h x = 1 := Subtype.ext ((L.reducedHeight_eq_one).mpr hx)
  exact (congrArg ξ he).trans (map_one ξ)

theorem relativeTwist_injective (h : M ≤ N) : Function.Injective (L.relativeTwist h) := by
  intro ξ ψ he
  apply PontryaginDual.ext
  intro y
  obtain ⟨x, rfl⟩ := L.relativeHeight_surjective h y
  exact DFunLike.congr_fun he x

instance relativeTwistsSelf (M : S.Levi) : Subsingleton (L.RelativeTwists (le_refl M)) := by
  constructor
  intro ξ ψ
  apply L.relativeTwist_injective
  apply ContinuousMonoidHom.ext
  intro x
  have hx : x.val ∈ L.domain M := by rw [← L.relativeDomain_self]; exact x.property
  rw [relativeTwist_trivial _ _ _ _ hx, relativeTwist_trivial _ _ _ _ hx]

end Level
end Langlands.TraceFormula.Ordinary.LeviInputs

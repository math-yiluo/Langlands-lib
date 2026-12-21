import Langlands.TraceFormula.Ordinary.LevelCharacter
import Langlands.TraceFormula.Ordinary.Invariant
import Langlands.TraceFormula.Ordinary.SpectralDescent

/-! # Unitary weighted characters and local invariantization -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Global
open scoped Classical CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}

namespace LeviInputs.Level

open WeightedFourier CentralFibre

variable (L : B.Level)

abbrev Rep (M : S.Levi) := CentralDatum.Level.Unitary.{u} (L.atLevi M)

/-- Heights at the selected places of a represented Levi. -/
abbrev height (M : S.Levi) := placesHeight F (B.group M).G (L.atLevi M).V

/-- The height subgroup on which the unitary class is given. -/
abbrev domain (M : S.Levi) := localDomain (L.atLevi M).V (B.group M).A.Z

/-- Twists which do not change the restriction to the height subgroup. -/
abbrev Twists (M : S.Levi) := Axis (L.height M) (L.domain M)

instance twistsMeasurable (M : S.Levi) : MeasurableSpace (L.Twists M) := borel _
instance twistsBorel (M : S.Levi) : BorelSpace (L.Twists M) := ⟨rfl⟩

/-- The unramified unitary twist as a character of the group of points. -/
def twist (M : S.Levi) (ξ : L.Twists M) :
    PlacesPoints F (B.group M).G (L.atLevi M).V →* Circle :=
  ξ.toMonoidHom.comp ((QuotientGroup.mk' _).comp (L.height M).rangeRestrict)

theorem twist_trivial (M : S.Levi) (ξ : L.Twists M) (z : L.domain M) :
    L.twist M ξ z.val = 1 := by
  have hz : (QuotientGroup.mk ((L.height M).rangeRestrict z.val) :
      ModCentre (L.height M) (L.domain M)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨z.val, z.property, rfl⟩
  exact (congrArg ξ hz).trans (map_one ξ)

/-- Local data for a regular imaginary contour for each proper pair.
The coordinates used to take the invariant image can be restricted to
a subset of the unitary dual. -/
structure SpectralOperators where
  measures : ∀ M, (L.atLevi M).Measures
  traceable : ∀ M (π : Rep.{u} L M), CentralDatum.Level.Traceable (measures M) π
  coordinates : ∀ M, Set (Rep.{u} L M)
  dξ : ∀ M, Measure (L.Twists M)
  haar : ∀ M, (dξ M).IsHaarMeasure
  op : ∀ N M : S.Levi, M < N → Rep.{u} L M → L.Twists M → WeightedOperators.{v} (L.Tests N)
  integrable : ∀ N M h π f, Integrable (fun ξ => (op N M h π ξ).trace f) (dξ M)

namespace SpectralOperators

variable {L} (D : L.SpectralOperators)

/-- Ordinary trace on the inducing group. -/
def ordinary (M : S.Levi) (π : L.Rep M) : L.Tests M →ₗ[ℂ] ℂ :=
  CentralDatum.Level.ordinaryTrace (D.measures M) π (D.traceable M π)

/-- Restriction of the weighted trace by the regular integral at height zero. -/
def proper (N M : S.Levi) (h : M < N) (π : L.Rep M) : L.Tests N →ₗ[ℂ] ℂ :=
  WeightedOperators.regular (L.height M) (L.domain M) (D.dξ M) (D.op N M h π) 1
    (fun f => WeightedOperators.integrable_mul_phase _ _ _ _ (D.integrable N M h π f))

theorem proper_apply (N M : S.Levi) (h : M < N) (π : L.Rep M) (f : L.Tests N) :
    D.proper N M h π f = ∫ ξ, operatorTrace ((D.op N M h π ξ).weight ∘L
      (D.op N M h π ξ).action f) ∂D.dξ M :=
  WeightedOperators.regular_one _ _ _ _ _ _

/-- Weighted characters including the ordinary diagonal. -/
def weighted (N M : S.Levi) (h : M ≤ N) (π : L.Rep M) : L.Tests N →ₗ[ℂ] ℂ :=
  if he : M = N then he ▸ D.ordinary M π else D.proper N M (lt_of_le_of_ne h he) π

@[simp] theorem weighted_self (M : S.Levi) (π : L.Rep M) :
    D.weighted M M le_rfl π = D.ordinary M π := by simp [weighted]

theorem weighted_proper (N M : S.Levi) (h : M < N) (π : L.Rep M) :
    D.weighted N M h.le π = D.proper N M h π := by simp [weighted, h.ne]

/-- Tempered trace coordinates when the selected classes are the tempered dual. -/
def coordinatesMap (M : S.Levi) : L.Tests M →ₗ[ℂ] (D.coordinates M → ℂ) :=
  LinearMap.pi fun π => D.ordinary M π.val

def properMap (N M : S.Levi) (h : M < N) : L.Tests N →ₗ[ℂ] (D.coordinates M → ℂ) :=
  LinearMap.pi fun π => D.proper N M h π.val

end SpectralOperators

/-- The invariant image condition in (2.3) for the chosen coordinates. -/
structure CharacterData extends SpectralOperators.{u,v} L where
  image : ∀ N M h f, toSpectralOperators.properMap N M h f ∈
    (toSpectralOperators.coordinatesMap M).range

namespace CharacterData

variable {L} (D : L.CharacterData)

def transforms : L.Transforms where
  parameter M := D.coordinates M
  trace := D.coordinatesMap
  weighted N M h := (D.properMap N M h).codRestrict _ (D.image N M h)

theorem match_phi (M : S.Levi) (π : L.Rep M) (hπ : π ∈ D.coordinates M)
    (N : S.Levi) (h : M < N) (f : L.Tests N) :
    D.weighted N M h.le π f = D.weighted M M le_rfl π (D.transforms.phi N M h f) := by
  rw [D.weighted_proper N M h, D.weighted_self]
  exact (congrFun (D.transforms.trace_phi N M h f) ⟨π, hπ⟩).symm

/-- The family of scalar evaluations for local and global spectral descent. -/
def values (N M : S.Levi) (h : M ≤ N) (π : L.Rep M) (f : L.Tests N) : ℂ :=
  D.weighted N M h π f

def lift (N M : S.Levi) (h : M < N) (f : L.Tests N) : L.Tests M :=
  D.transforms.phi N M h f

end CharacterData
end LeviInputs.Level

open LeviSystem

variable {L : B.Level} (D : L.CharacterData)

/-- The local invariant character in a Levi overgroup, extended by zero
outside the overgroups of the inducing Levi. -/
def invariantCharacterOn (N M : S.Levi) (π : L.Rep M) (f : L.Tests N) : ℂ :=
  localTerm D.lift D.values N M π f

/-- The unitary local term of (3.13), including non-tempered classes. -/
def invariantCharacter (M : S.Levi) (π : L.Rep M) (f : L.Tests S.ambient) : ℂ :=
  invariantCharacterOn D S.ambient M π f

theorem invariantCharacterOn_eq (N M : S.Levi) (h : M ≤ N) (π : L.Rep M) (f : L.Tests N) :
    invariantCharacterOn D N M π f = D.weighted N M h π f -
      ∑ K : S.Levi, if hk : K < N then invariantCharacterOn D K M π (D.lift N K hk f)
        else 0 := by
  unfold invariantCharacterOn
  rw [localTerm_eq, weightedTerm, dite_eq_left h]
  rfl

theorem invariantCharacterOn_self (M : S.Levi) (π : L.Rep M) (f : L.Tests M) :
    invariantCharacterOn D M M π f = D.ordinary M π f := by
  simp only [invariantCharacterOn, localTerm_self, LeviInputs.Level.CharacterData.values,
    D.weighted_self]

theorem invariantCharacterOn_zero (N M : S.Levi) (h : ¬ M ≤ N) (π : L.Rep M) (f : L.Tests N) :
    invariantCharacterOn D N M π f = 0 := localTerm_zero D.lift D.values N M π f h

theorem invariantCharacterOn_of_coordinate (N M : S.Levi) (h : M < N) (π : L.Rep M)
    (hπ : π ∈ D.coordinates M) (f : L.Tests N) : invariantCharacterOn D N M π f = 0 :=
  localTerm_of_match D.lift D.values M π (D.match_phi M π hπ) N h f

end Langlands.TraceFormula.Ordinary

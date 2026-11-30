import Langlands.TraceFormula.AdelicSmoothingCompactBounds
import Langlands.TraceFormula.SplitWeilCuspidalFactor
import Langlands.TraceFormula.FinitePlaceOrbitIsolation

/-! # Compact elliptic bounds for averaged ordinary and Weil tensors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.BaseChange Langlands.JacquetLanglands
open AdelicGroupAutomorphism

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (m n : ℕ) (v : FinitePlace K)

local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "A" => FiniteCompletion K v
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "C" => Fin (m + 1) → A
local notation "GLA" => Langlands.GeneralLinear n A
local notation "Gf" => FiniteAdelicGroupPoints K G
local notation "Wf" => FiniteAdelicGroupPoints K W
local notation "MG" => fun w : FinitePlace K => PlaceGroupPoints K G (Sum.inr w)
local notation "MW" => fun w : FinitePlace K => PlaceGroupPoints K W (Sum.inr w)
local notation "JG" => fun w : FinitePlace K => glIntegralFamily K n (Sum.inr w)
local notation "JW" => fun w : FinitePlace K => localIntegralFamily K L n (Sum.inr w)

private local instance : Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : DecidableEq (FinitePlace K) := Classical.decEq _

/-- For a fixed split cutoff place, the prescribed compact clopen bounds at
the finite places and compact archimedean bounds give common compact elliptic
bounds for the two positive averages. On the Weil side a single upper
place realizes the ellipticity of the ordered product. -/
def SplitAveragedOrbitBoundsStatement : Prop :=
  ∀ (σ : L ≃ₐ[K] L) (c : B ≃ₐ[A] C),
    (∀ x, c (localGalois K L σ (.inr v) x) = splitCyclicShift A (m + 1) (c x)) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of K)))
      (iG : T.toGrp ⟶ G) (_hiG : Function.Injective (characterRestrict iG))
      [(characterRestrict iG).range.FiniteIndex]
      (iW : T.toGrp ⟶ W) (_hiW : Function.Injective (characterRestrict iW))
      [(characterRestrict iW).range.FiniteIndex]
      (I : Type u) [Fintype I] (_iso : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
      (s : Finset (FinitePlace K)), v ∈ s →
      IsClopen (finiteTensorTail K G s JG : Set Gf) →
      IsClopen (finiteTensorTail K W s JW : Set Wf) →
      IsCompact {x : Gf | ∀ w, finiteTensorProjection K G w x ∈ JG w} →
      IsCompact {x : Wf | ∀ w, finiteTensorProjection K W w x ∈ JW w} →
    ∀ (IG : Set (InfiniteAdelicGroupPoints K G)) (IW : Set (InfiniteAdelicGroupPoints K W)),
      IsCompact IG → IsCompact IW →
    ∀ (offG : (w : FinitePlace K) → Set (MG w)) (offW : (w : FinitePlace K) → Set (MW w)),
      (∀ w ∈ s, w ≠ v → IsCompact (offG w) ∧ IsClopen (offG w)) →
      (∀ w ∈ s, w ≠ v → IsCompact (offW w) ∧ IsClopen (offW w)) →
    ∀ (lower : Set GLA) (upper : Set (Fin (m + 1) → GLA)),
      IsCompact lower → IsClopen lower → IsCompact upper → IsClopen upper →
      (∀ x ∈ lower, IsRegularElliptic x) →
      (∀ x ∈ upper, IsRegularElliptic (List.ofFn x).prod) →
    let eG := localGLHomeomorph K n (.inr v)
    let eW := (localPointsHomeomorph K L n (.inr v)).trans
      ((localSplitGLHomeomorph K L v m n c).trans (splitGLCoordinates A n (m + 1)))
    let CG := Function.update offG v (eG ⁻¹' lower)
    let CW := Function.update offW v (eW ⁻¹' upper)
    let ΩG : Set (AdelicGroupPoints K G) := {x | infinite K G x ∈ IG ∧
      (∀ w ∉ s, atPlace K G (.inr w) x ∈ JG w) ∧ ∀ w ∈ s, atPlace K G (.inr w) x ∈ CG w}
    let ΩW : Set (AdelicGroupPoints K W) := {x | infinite K W x ∈ IW ∧
      (∀ w ∉ s, atPlace K W (.inr w) x ∈ JW w) ∧ ∀ w ∈ s, atPlace K W (.inr w) x ∈ CW w}
    let Φ := cyclicWeilAdelicMap K L n
    let N := fun x : AdelicGroupPoints K W =>
      ((List.range (m + 1)).map fun k => adelicAut K (unitGaloisAut K L G (σ ^ k)) x).prod
    ∃ (w : FinitePlace L) (DG : Set (normOneSubgroup K G)) (DW : Set (normOneSubgroup K W)),
      IsCompact DG ∧ IsCompact DW ∧
      (∀ x ∈ DG, IsRegularElliptic (show GLA from eG (atPlace K G (.inr v) x))) ∧
      (∀ x ∈ DW, IsRegularElliptic (FiniteAdelicGL.localProjection L n w (AdelicGL.finite L n (Φ (N x))))) ∧
      (∀ (ρ : Measure (intrinsicSubgroup K T)) (f : AdelicGroupPoints K G → ℂ), Function.support f ⊆ ΩG →
        Function.support (normOnePositiveAverage K G T iG ρ f) ⊆ DG) ∧
      (∀ (ρ : Measure (intrinsicSubgroup K T)) (f : AdelicGroupPoints K W → ℂ), Function.support f ⊆ ΩW →
        Function.support (normOnePositiveAverage K W T iW ρ f) ⊆ DW)

theorem splitAveragedOrbitBounds : SplitAveragedOrbitBoundsStatement K L m n v := by
  intro σ c hShift T iG hiG _ iW hiW _ I _ iso s hv hTailG hTailW hIntG hIntW
    IG IW hIG hIW offG offW hOffG hOffW lower upper hLower hLc hUpper hUc
    hEllG hEllW eG eW CG CW ΩG ΩW Φ N
  have hSetsG (w : FinitePlace K) (hw : w ∈ s) : IsCompact (CG w) ∧ IsClopen (CG w) := by
    by_cases h : w = v
    · subst w
      simp only [CG, Function.update_self]
      exact ⟨eG.toHomeomorph.isCompact_preimage.mpr hLower, hLc.preimage eG.continuous⟩
    · simpa only [CG, Function.update_of_ne h] using hOffG w hw h
  have hSetsW (w : FinitePlace K) (hw : w ∈ s) : IsCompact (CW w) ∧ IsClopen (CW w) := by
    by_cases h : w = v
    · subst w
      simp only [CW, Function.update_self]
      exact ⟨eW.toHomeomorph.isCompact_preimage.mpr hUpper, hUc.preimage eW.continuous⟩
    · simpa only [CW, Function.update_of_ne h] using hOffW w hw h
  obtain ⟨DG, hDG, hPG, hAG⟩ := adelicSmoothingCompactBounds K G s JG T iG hiG I iso
    hTailG hIntG IG hIG CG hSetsG
  obtain ⟨DW, hDW, hPW, hAW⟩ := adelicSmoothingCompactBounds K W s JW T iW hiW I iso
    hTailW hIntW IW hIW CW hSetsW
  obtain ⟨w, e, he, he', hProj⟩ := splitWeilNormProjection K L n v m σ c hShift
  have hPow (k : ℕ) : unitGaloisAut K L G σ ^ k = unitGaloisAut K L G (σ ^ k) :=
    (map_pow (unitGaloisAutHom K L G) σ k).symm
  refine ⟨w.val, DG, DW, hDG, hDW, ?_, ?_, hAG, hAW⟩
  · intro x hx
    have h := hPG x hx v hv
    simp only [CG, Function.update_self, Set.mem_preimage] at h
    exact hEllG _ h
  · intro x hx
    have h := hPW x hx v hv
    simp only [CW, Function.update_self, Set.mem_preimage] at h
    let product : GLA := (List.ofFn
      (splitWeilLocalCoordinates K L n v m c (atPlace K W (.inr v) x))).prod
    have hProduct : IsRegularElliptic product := hEllW _ h
    have hImage : IsRegularElliptic (generalLinearRingEquiv e he he' product) :=
      (generalLinearRingEquiv_isRegularElliptic_iff e he he' product).mpr hProduct
    have hEq := hProj (x : AdelicGroupPoints K W)
    dsimp only at hEq
    rw [show FiniteAdelicGL.localProjection L n w.val (AdelicGL.finite L n (Φ (N x))) =
      generalLinearRingEquiv e he he' product by simpa only [Φ, N, product, hPow] using hEq]
    exact hImage

end Langlands.TraceFormula

import Langlands.TraceFormula.AuxiliaryCuspFormTensor
import Langlands.TraceFormula.WeilAdelicFactorEquivalences
import Langlands.Global.AdelicLocalInclusion

/-! # Inclusion of an upper finite matrix factor through Weil restriction -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open Langlands.Global hiding FinitePlace InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped CategoryTheory.MonObj FiniteExtension

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 260000

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)
  [IsAffine (cyclicWeilGroup K L (r + 1)).X.left]

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "d" => cyclicWeilAdelicHomeomorph K L r

/-- A finite Weil point that is trivial in every coordinate except the named
one becomes precisely the local matrix inclusion in the upper adelic group. -/
def WeilFiniteLocalInclusionStatement : Prop :=
  ∀ (v : Langlands.Global.FinitePlace K) (q : FinitePlacesAbove L v)
    (a : PlaceGroupPoints K W (.inr v)) (b : FiniteLocalGL L n q.1),
    let B := finiteTensorGLCoordinates K L v n (localPointsHomeomorph K L n (.inr v) a)
    B q = b → (∀ q' : FinitePlacesAbove L v, q' ≠ q → B q' = 1) →
    d (ofPlace K W (.inr v) a) =
      AdelicGL.ofFinite L n (FiniteAdelicGL.localInclusion L n q.1 b)

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme in
theorem weilFiniteLocalInclusion : WeilFiniteLocalInclusionStatement K L r := by
  intro v q a b B hq hother
  let x := ofPlace K W (.inr v) a
  apply AdelicGL.ext_infinite_finite
  · rw [AdelicGL.infinite_ofFinite]
    apply Units.ext
    apply Matrix.ext
    intro i j
    funext w
    let v' := w.comap (algebraMap K L)
    let w' : InfinitePlacesAbove L v' := ⟨w, ⟨rfl⟩⟩
    have h := cyclicWeilAdelicMap_infiniteProjection K L n v' w' x
    change _ = Matrix.GeneralLinearGroup.map (infiniteWeilCoefficient K L v' w')
      (localPointsEquiv K L n (.inl v') (atPlace K W (.inl v') (ofPlace K W (.inr v) a))) at h
    rw [atPlace_ofPlace_of_ne K W _ _ (by simp), map_one, map_one] at h
    have he := congrArg (fun g : GeneralLinear n w.Completion => g.val i j) h
    rw [← cyclicWeilAdelicHomeomorph_apply K L r x] at he
    change ((d x).val i j).1 w = (1 : Matrix (Fin n) (Fin n) w.Completion) i j at he
    change ((d x).val i j).1 w = ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing L)) i j) w
    rw [he]
    by_cases hij : i = j <;> simp only [Matrix.one_apply, hij, ite_true, ite_false] <;> rfl
  · rw [AdelicGL.finite_ofFinite]
    apply FiniteAdelicGL.ext_localProjection
    intro w
    have hloc (v' : Langlands.Global.FinitePlace K) (q' : FinitePlacesAbove L v') :
        FiniteAdelicGL.localProjection L n q'.1 (AdelicGL.finite L n (d x)) =
          finiteTensorGLCoordinates K L v' n
            (localPointsHomeomorph K L n (.inr v') (atPlace K W (.inr v') x)) q' := by
      rw [cyclicWeilAdelicHomeomorph_apply, cyclicWeilAdelicMap_finiteProjection K L n v' q',
        finiteWeilMatrixCoordinates_apply]
      rfl
    rcases eq_or_ne w q.1 with rfl | hwq
    · rw [hloc v q, show atPlace K W (.inr v) x = a from atPlace_ofPlace_same K W _ _,
        FiniteAdelicGL.localProjection_localInclusion]
      exact hq
    · rw [FiniteAdelicGL.localProjection_localInclusion_of_ne L n _ _ hwq]
      by_cases hw : w.under (𝓞 K) = v
      · let q' : FinitePlacesAbove L v := ⟨w, hw ▸ liesOver_under w⟩
        rw [hloc v q', show atPlace K W (.inr v) x = a from atPlace_ofPlace_same K W _ _]
        exact hother q' (fun h => hwq (congrArg Subtype.val h))
      · let q' : FinitePlacesAbove L (w.under (𝓞 K)) := ⟨w, inferInstance⟩
        rw [hloc _ q',
          show atPlace K W (.inr (w.under (𝓞 K))) x = 1 from atPlace_ofPlace_of_ne K W _ _
            (fun hh => hw (Sum.inr.inj hh)) a,
          map_one, map_one]
        rfl

/-- At a unique extension place, the scheme local group inclusion corresponds
to the entire actual upper matrix group at that place. -/
theorem cyclicWeilAdelicHomeomorph_ofPlace_unique
    (v : Langlands.Global.FinitePlace K) (q : FinitePlacesAbove L v)
    (hq : ∀ q' : FinitePlacesAbove L v, q' = q) (a : PlaceGroupPoints K W (.inr v)) :
    d (ofPlace K W (.inr v) a) =
      AdelicGL.ofFinite L n (FiniteAdelicGL.localInclusion L n q.1
        (uniqueFiniteLocalMatrixEquiv K L n v q hq (localPointsHomeomorph K L n (.inr v) a))) := by
  refine weilFiniteLocalInclusion K L r v q a _ ?_ (fun q' hn => (hn (hq q')).elim)
  exact (uniqueFiniteLocalMatrixEquiv_apply K L n v q hq _).symm

/-- Include one actual upper completion into the local points of the Weil group at the
base place, with identity at the other completions above that place. -/
def weilFiniteCoordinateInclusion (v : Langlands.Global.FinitePlace K) (q : FinitePlacesAbove L v) :
    FiniteLocalGL L n q.1 →ₜ* PlaceGroupPoints K W (.inr v) := by
  classical
  let E := (localPointsHomeomorph K L n (.inr v)).trans (finiteTensorGLCoordinates K L v n)
  let M := fun q' : FinitePlacesAbove L v => FiniteLocalGL L n q'.1
  let T : FiniteLocalGL L n q.1 →ₜ* (∀ q' : FinitePlacesAbove L v, FiniteLocalGL L n q'.1) :=
    { toMonoidHom := MonoidHom.mulSingle M q
      continuous_toFun := continuous_mulSingle (A := M) q }
  exact (ContinuousMonoidHom.toContinuousMonoidHom E.symm).comp T

theorem cyclicWeilAdelicHomeomorph_ofPlace_coordinate
    (v : Langlands.Global.FinitePlace K) (q : FinitePlacesAbove L v) (b : FiniteLocalGL L n q.1) :
    d (ofPlace K W (.inr v) (weilFiniteCoordinateInclusion K L r v q b)) =
      AdelicGL.ofFinite L n (FiniteAdelicGL.localInclusion L n q.1 b) := by
  classical
  let E := (localPointsHomeomorph K L n (.inr v)).trans (finiteTensorGLCoordinates K L v n)
  let M := fun q' : FinitePlacesAbove L v => FiniteLocalGL L n q'.1
  let x : ∀ q', M q' := Pi.mulSingle q b
  have he : E (weilFiniteCoordinateInclusion K L r v q b) = x := E.apply_symm_apply x
  apply weilFiniteLocalInclusion K L r v q _ b
  · change E (weilFiniteCoordinateInclusion K L r v q b) q = b
    rw [he]
    exact Pi.mulSingle_eq_same (M := M) q b
  · intro q' hq'
    change E (weilFiniteCoordinateInclusion K L r v q b) q' = 1
    rw [he]
    exact Pi.mulSingle_eq_of_ne (M := M) hq' b

end Langlands.TraceFormula

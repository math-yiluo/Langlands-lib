import Langlands.TraceFormula.Ordinary.LevelDistribution
import Langlands.TraceFormula.Ordinary.LeviDescent

/-! # Invariantization on finite-place central tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F}

/-- Geometric inputs for the semistandard Levis of one group. Each group
represents the indicated subgroup functor, with the same adelic centre
and character under the inclusions. -/
structure LeviInputs (S : LeviSystem F) where
  group : S.Levi → GlobalInput F
  inclusion : ∀ M, (group M).G ⟶ S.G
  represents : ∀ M : S.Levi, M.val.IsRepresentedBy (inclusion M)
  Z : Subgroup (AdelicGroupPoints F S.G)
  ζ : Z →* Circle
  centre : ∀ M, (group M).A.Z ≃* Z
  centre_map : ∀ M z, (centre M z).val = AdelicGroupPoints.map F _ _ (inclusion M) z.val
  character : ∀ M z, ζ (centre M z) = (group M).A.ζ z

namespace LeviInputs

variable (B : LeviInputs S)

/-- The unrefined spectra on all Levis. -/
abbrev Spectra := ∀ M : S.Levi, GlobalInput.Spectrum.{u} (B.group M)

/-- A common finite set of places and compatible test domains. -/
structure Level where
  V : Finset (Place F)
  atLevi : ∀ M, (B.group M).A.Level
  places : ∀ M, (atLevi M).V = V

namespace Level

variable {B} (L : B.Level)

abbrev Tests (M : S.Levi) := ↥(L.atLevi M).space

/-- Coordinates of the invariant Hecke images. `trace M` is the ordinary
tempered transform and `weighted N M h` takes values in its image. -/
structure Transforms where
  parameter : S.Levi → Type v
  trace : ∀ M, L.Tests M →ₗ[ℂ] (parameter M → ℂ)
  weighted : ∀ N M : S.Levi, M < N → L.Tests N →ₗ[ℂ] (trace M).range

namespace Transforms

variable {L} (W : L.Transforms)

/-- One linear section of the ordinary tempered trace image. -/
def representative (M : S.Levi) : (W.trace M).range →ₗ[ℂ] L.Tests M :=
  ((W.trace M).rangeRestrict.exists_rightInverse_of_surjective
    (W.trace M).range_rangeRestrict).choose

theorem trace_representative (M : S.Levi) (x : (W.trace M).range) :
    W.trace M (W.representative M x) = x.val :=
  congrArg Subtype.val (DFunLike.congr_fun
    ((W.trace M).rangeRestrict.exists_rightInverse_of_surjective
      (W.trace M).range_rangeRestrict).choose_spec x)

/-- A Hecke representative of the weighted invariant image. -/
def phi (N M : S.Levi) (h : M < N) : L.Tests N →ₗ[ℂ] L.Tests M :=
  (W.representative M).comp (W.weighted N M h)

theorem trace_phi (N M : S.Levi) (h : M < N) (f : L.Tests N) :
    W.trace M (W.phi N M h f) = (W.weighted N M h f).val :=
  W.trace_representative M _

end Transforms

def geometric (M : S.Levi) (f : L.Tests M) : ℂ := (B.group M).J (L.atLevi M) f

def radius (P : B.Spectra) (t : ℝ) (M : S.Levi) (f : L.Tests M) : ℂ :=
  (B.group M).JAt (P M) (L.atLevi M) t f

end Level
end LeviInputs

open LeviSystem

variable {B : LeviInputs S} {L : B.Level} (W : L.Transforms) (P : B.Spectra)

/-- Proper Levi subtraction for (2.2), using a Hecke lift of each image in (2.3). -/
def invariantOn : ∀ M, L.Tests M → ℂ :=
  subtractProper S.weight (fun N M h => W.phi N M h) L.geometric

/-- Proper Levi subtraction for (3.2) at the specified radius. -/
def invariantAtOn (t : ℝ) : ∀ M, L.Tests M → ℂ :=
  subtractProper S.weight (fun N M h => W.phi N M h) (L.radius P t)

/-- The ambient term of (2.2). -/
def invariant (f : L.Tests S.ambient) : ℂ := invariantOn W S.ambient f

/-- The ambient term of (3.2). -/
def invariantAt (t : ℝ) (f : L.Tests S.ambient) : ℂ := invariantAtOn W P t S.ambient f

theorem invariantOn_eq (N : S.Levi) (f : L.Tests N) :
    invariantOn W N f = (B.group N).J (L.atLevi N) f -
      ∑ M : S.Levi, if h : M < N then S.weight N M * invariantOn W M (W.phi N M h f) else 0 :=
  subtractProper_eq S.weight (fun N M h => W.phi N M h) L.geometric N f

theorem invariantAtOn_eq (t : ℝ) (N : S.Levi) (f : L.Tests N) :
    invariantAtOn W P t N f = (B.group N).JAt (P N) (L.atLevi N) t f -
      ∑ M : S.Levi, if h : M < N then
        S.weight N M * invariantAtOn W P t M (W.phi N M h f) else 0 :=
  subtractProper_eq S.weight (fun N M h => W.phi N M h) (L.radius P t) N f

theorem invariantAtOn_neg {t : ℝ} (ht : t < 0) (N : S.Levi) (f : L.Tests N) :
    invariantAtOn W P t N f = 0 := by
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    rw [invariantAtOn_eq, GlobalInput.JAt_neg _ _ _ ht, Finset.sum_eq_zero, sub_zero]
    intro M _
    split
    · next h => rw [ih M h, mul_zero]
    · rfl

variable (hJ : ∀ M, ∀ g : (B.group M).A.D.normOne,
  HasSum (fun i => (P M).terms.J i g) ((B.group M).T.normOneJ g.val))

include hJ in
theorem hasSum_invariantAtOn (N : S.Levi) (f : L.Tests N) :
    HasSum (fun t => invariantAtOn W P t N f) (invariantOn W N f) :=
  hasSum_subtractProper S.weight (fun N M h => W.phi N M h) L.geometric (L.radius P)
    (fun M => (B.group M).hasSum_JAt (P M) (L.atLevi M) (hJ M)) N f

include hJ in
theorem hasSum_invariantAt (f : L.Tests S.ambient) :
    HasSum (fun t => invariantAt W P t f) (invariant W f) :=
  hasSum_invariantAtOn W P hJ S.ambient f

include hJ in
theorem summable_norm_invariantAt (f : L.Tests S.ambient) :
    Summable fun t => ‖invariantAt W P t f‖ :=
  (hasSum_invariantAt W P hJ f).summable.norm

end Langlands.TraceFormula.Ordinary

import Langlands.Stabilization.TwistedElliptic.InnerStabilizerLocal
import Langlands.Stabilization.TwistedElliptic.TraceDensityInsertion

/-! # The one-place stabilizer and the Haar volume of a tube -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct MeasureTheory Metric
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {H I G : GroupScheme (Spec (CommRingCat.of F))}

namespace AdelicPair

open GeometricTransport

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R) (x : P.Rep)

/-- Local points conjugated into the image of `P.a` over the tensor product
of the algebraic closure with the completion. -/
def stabAt (p : Place F) : Subgroup (PlaceGroupPoints F P.H p) :=
  let A := AlgebraicClosure F ⊗[F] (placeCompletion F p)
  let z := Lie.affineMap P.H ((specialize p).restrictScalars F) x.val
  (P.A.affinePointsTarget P.a (CommAlgCat.of F A)).range.comap
    ((MulAut.conj z).toMonoidHom.comp (Lie.affineMap P.H Algebra.TensorProduct.includeRight))

theorem stab_isPlacewise : TraceDensity.IsPlacewise (P.stab x) (P.stabAt x) := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.A.X.left := isAffine_of_isAffineHom P.A.X.hom
  intro g
  rw [P.mem_stab, mem_range_iff_specialize P.a P.closedA]
  apply forall_congr'
  intro p
  rw [map_mul, map_mul, map_inv, specialize_extend]
  rfl

end AdelicPair

namespace TraceDensity

variable {S : Subgroup (AdelicGroupPoints F H)} {p : Place F}

theorem outside_singleton (S : Subgroup (AdelicGroupPoints F H)) (p : Place F) :
    outside S {p} = away S p := by
  ext g
  simp [mem_outside, away]

variable [IsAffine H.X.left] {K : Type v} [NontriviallyNormedField K]
  {n d : ℕ} {M : AdelicGroupPoints F H → Matrix (Fin n) (Fin n) K}

/-- A one-place tube is a box with a single exceptional place. -/
theorem Chart.tube_eq_box (c : Chart (atOnly S p) M d) (C : Set (outside S {p})) (r : ℝ) :
    c.tube (Subtype.val '' C) r = box {p} (Subtype.val '' C)
      (fun _ t => Subtype.val '' (c.param '' ball 0 t)) r := by
  have comm (x : Fin d → K) (b : outside S {p}) :
      (c.param x).val * b.val = b.val * (c.param x).val := by
    apply ext_atPlace F H
    intro q
    rw [map_mul, map_mul]
    by_cases hq : q = p
    · rw [((mem_outside _ _ _).mp b.property).2 q (Finset.mem_singleton.mpr hq),
        mul_one, one_mul]
    · rw [((mem_atOnly _ _ _).mp (c.param x).property).2 q hq, one_mul, mul_one]
  ext g
  constructor
  · rintro ⟨x, hx, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨_, ⟨b, hb, rfl⟩, fun _ => (c.param x).val, fun _ _ => ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    simpa using comm x b
  · rintro ⟨_, ⟨b, hb, rfl⟩, f, hf, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hf p (Finset.mem_singleton_self _)
    refine ⟨x, hx, _, ⟨b, hb, rfl⟩, ?_⟩
    simpa [← he] using (comm x b).symm

/-- The same outside mass multiplies every local chart volume. -/
theorem BoxMeasures.tube {m : Measure S} {dm : ∀ q, Measure (atOnly S q)}
    (b : BoxMeasures m dm) (C : Set (outside S {p})) (c : Chart (atOnly S p) M d) (r : ℝ) :
    ((m.map Subtype.val) (c.tube (Subtype.val '' C) r)).toReal =
      (b.away {p} C).toReal * (dm p (c.param '' ball 0 r)).toReal := by
  rw [c.tube_eq_box, b.formula, Finset.prod_singleton, sliceMass,
    Set.preimage_image_eq _ Subtype.val_injective]
  intro q hq
  obtain rfl := Finset.mem_singleton.mp hq
  rintro _ ⟨x, _, rfl⟩
  exact x.property

end TraceDensity

end Langlands.Stabilization.TwistedElliptic

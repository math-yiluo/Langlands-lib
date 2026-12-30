import Langlands.Stabilization.TwistedElliptic.SpecialSpace
import Langlands.Stabilization.TwistedElliptic.AdelicTransport

/-! # Transport of stabilizer measures for a special point -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u v

namespace TraceDensity

variable {B C : Type v} [Group B] [TopologicalSpace B]
  [Group C] [TopologicalSpace C]
  {K : Type u} [NontriviallyNormedField K] {n : ℕ}

/-- The ratio for charts into two different groups, computed from
geometrically equivalent representations. -/
def LocalRatio (S : Subgroup B) (T : Subgroup C)
    (M : B → Matrix (Fin n) (Fin n) K) (N : C → Matrix (Fin n) (Fin n) K)
    (mult : ℕ) (U : ℝ → Set B) (V : ℝ → Set C) (a : ℝ) : Prop :=
  ∃ (d : ℕ) (c : Chart S M d) (e : Chart T N d),
    c.gram.det ≠ 0 ∧ e.gram.det ≠ 0 ∧ U = c.tube {1} ∧ V = e.tube {1} ∧
      a = c.density mult / e.density mult

theorem LocalRatio.pos {S : Subgroup B} {T : Subgroup C}
    {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}
    {mult : ℕ} {U : ℝ → Set B} {V : ℝ → Set C} {a : ℝ} (h : LocalRatio S T M N mult U V a) :
    0 < a := by
  obtain ⟨d, c, e, hc, he, _, _, rfl⟩ := h
  exact div_pos (c.density_pos mult hc) (e.density_pos mult he)

variable {F : Type u} [Field F] [NumberField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}

/-- At every exceptional place, use the local normalized absolute value. -/
def RatioAt (S : Subgroup (AdelicGroupPoints F H)) (T : Subgroup (AdelicGroupPoints F J))
    (ρ : MatrixRepresentation H (Fin n)) (τ : MatrixRepresentation J (Fin n))
    (U : ℝ → Set (AdelicGroupPoints F H)) (V : ℝ → Set (AdelicGroupPoints F J))
    (a : ℝ) : Place F → Prop
  | .inl w =>
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    LocalRatio (K := w.Completion) (atOnly S (.inl w)) (atOnly T (.inl w))
      (fun g => (ρ.affineMatrix (CommAlgCat.of F w.Completion)
        (AdelicGroupPoints.atInfinitePlace F H w g)).val)
      (fun g => (τ.affineMatrix (CommAlgCat.of F w.Completion)
        (AdelicGroupPoints.atInfinitePlace F J w g)).val) w.mult U V a
  | .inr v =>
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    LocalRatio (K := FiniteCompletion F v) (atOnly S (.inr v)) (atOnly T (.inr v))
      (fun g => (ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))
        (AdelicGroupPoints.atFinitePlace F H v g)).val)
      (fun g => (τ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))
        (AdelicGroupPoints.atFinitePlace F J v g)).val) 1 U V a

/-- Elements supported off a finite set of places. -/
def outside (S : Subgroup (AdelicGroupPoints F H)) (s : Finset (Place F)) :=
  S ⊓ ⨅ p ∈ s, (AdelicGroupPoints.atPlace F H p).toMonoidHom.ker

/-- Product of a set away from `s` and the specified one-place sets on `s`. -/
def box (s : Finset (Place F)) (D : Set B) (U : Place F → ℝ → Set B) (r : ℝ) : Set B :=
  {g | ∃ b ∈ D, ∃ f : Place F → B, (∀ p ∈ s, f p ∈ U p r) ∧
    g = b * (s.toList.map f).prod}

end TraceDensity

namespace GeometricTransport

open TensorProduct

variable {F : Type u} [Field F] [NumberField F]
  {I H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- A geometric adele specialized to a completion, retaining geometric coefficients. -/
def specialize (p : Place F) : GeomAdeles F →ₐ[K] (K ⊗[F] (placeCompletion F p)) :=
  Algebra.TensorProduct.map (AlgHom.id K K) (adeleProjection F p)

/-- The geometric coefficient ring at one place, with no choice of embedding. -/
abbrev LocalCoefficients (p : Place F) := K ⊗[F] (placeCompletion F p)

/-- Evaluate the adelic coordinates at one place, retaining the geometric factor. -/
def specializePoint (H : GroupScheme (Spec (CommRingCat.of F))) (p : Place F) :
    WidePoints H →* Lie.AffinePoints H (LocalCoefficients p) :=
  Lie.affineMap H ((specialize p).restrictScalars F)

/-- The map on points with geometric local coefficients. -/
def localMap (i : I ⟶ H) (p : Place F) :
    Lie.AffinePoints I (LocalCoefficients p) →* Lie.AffinePoints H (LocalCoefficients p) :=
  I.affinePointsTarget i (CommAlgCat.of F (LocalCoefficients p))

theorem specializePoint_wideMap (i : I ⟶ H) (p : Place F) (y : WidePoints I) :
    specializePoint H p (wideMap i y) = localMap i p (specializePoint I p y) :=
  (Category.assoc _ y i.hom.hom).symm

end GeometricTransport

namespace Enlargement

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- Descent of the enlarged ambient group by the original twisting cochain.
The centre added in the enlargement is fixed by the inner action. -/
structure Inner where
  B : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive B
  e : overClosure B ≅ overClosure P.H
  descent : ∀ (σ : Gal F) (g : Geom B),
    let u := GaloisH1.onPoints P.j (D.u σ)
    geomIso e (σ • g) = u * (σ • geomIso e g) * u⁻¹

namespace Inner

open TraceDensity

variable {P D} (Y : P.Inner D)

/-- The inner isomorphism applied to points over the geometric adeles. -/
def wide : WidePoints Y.B →* WidePoints P.H :=
  let b := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) Y.B (GeomAdeles F)
  let h := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) P.H (GeomAdeles F)
  let f := (overClosure Y.B).affinePointsTarget Y.e.hom
    (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F))
  h.toMonoidHom.comp (f.comp b.symm.toMonoidHom)

/-- `Iₓ,₁(𝔸)` inside the original enlarged group. -/
def stabilizer (x : WidePoints P.H) : Subgroup (AdelicGroupPoints F Y.B) :=
  (wideMap P.i).range.comap ((MulAut.conj x).toMonoidHom.comp (Y.wide.comp (extend Y.B)))

theorem mem_stabilizer (x : WidePoints P.H) (g : AdelicGroupPoints F Y.B) :
    g ∈ Y.stabilizer x ↔ x * Y.wide (extend Y.B g) * x⁻¹ ∈ (wideMap P.i).range := Iff.rfl

/-- Closed embeddings giving equivalent representations over the algebraic closure. -/
def Matched {n : ℕ} (ρ : MatrixRepresentation Y.B (Fin n))
    (τ : MatrixRepresentation P.H (Fin n)) : Prop :=
  IsClosedSubgroup ρ ∧ IsClosedSubgroup τ ∧
    ∃ A : (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ, ∀ g : Geom Y.B,
      A * ρ.affineMatrix (CommAlgCat.of F (AlgebraicClosure F)) g * A⁻¹ =
        τ.affineMatrix (CommAlgCat.of F (AlgebraicClosure F)) (geomIso Y.e g)

open GeometricTransport

/-- The stronger condition that a single geometric adelic correction works
at all places outside the exceptional set. -/
def GlobalOutsideMap (x : WidePoints P.H) (s : Finset (Place F))
    (e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s) : Prop :=
  ∃ y : WidePoints P.I, ∀ g : outside (Y.stabilizer x) s,
    extend P.H (e g).val = (wideMap P.i y * x) * Y.wide (extend Y.B g.val) *
      (wideMap P.i y * x)⁻¹

/-- One adelic homeomorphism realized at each place outside `s` by a
geometric local correction of the inner isomorphism. The correction at a
place works for all elements of the outside subgroup. -/
def OutsideMap (x : WidePoints P.H) (s : Finset (Place F))
    (e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s) : Prop :=
  ∀ p ∉ s, ∃ y : Lie.AffinePoints P.I (LocalCoefficients p),
    ∀ g : outside (Y.stabilizer x) s,
      specializePoint P.H p (extend P.H (e g).val) =
        (localMap P.i p y * specializePoint P.H p x) *
          specializePoint P.H p (Y.wide (extend Y.B g.val)) *
          (localMap P.i p y * specializePoint P.H p x)⁻¹

/-- Specializing a uniform correction gives the placewise formula. -/
theorem GlobalOutsideMap.outsideMap {Y : P.Inner D} {x : WidePoints P.H}
    {s : Finset (Place F)} {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (h : Y.GlobalOutsideMap x s e) : Y.OutsideMap x s e := by
  obtain ⟨y, hy⟩ := h
  intro p _
  refine ⟨specializePoint P.I p y, fun g => ?_⟩
  rw [hy, map_mul, map_mul, map_inv, map_mul, specializePoint_wideMap]

/-- Compare the measure of shrinking boxes with that for the rational model.
The factor away from the exceptional places is identified by inner conjugation. -/
def IsTransport (x : WidePoints P.H) (m : Measure (Y.stabilizer x)) : Prop :=
  m.IsHaarMeasure ∧ m.IsMulRightInvariant ∧
  ∃ (di : AdelicMeasure P.I) (n : ℕ) (ρ : MatrixRepresentation Y.B (Fin n))
    (τ : MatrixRepresentation P.H (Fin n)) (s : Finset (Place F))
    (e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s)
    (U : Place F → ℝ → Set (AdelicGroupPoints F Y.B))
    (V : Place F → ℝ → Set (AdelicGroupPoints F P.H)) (a : Place F → ℝ),
    IsConnectedTamagawa di ∧ Y.Matched ρ τ ∧ Y.OutsideMap x s e ∧
    (∀ p ∈ s, RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ (U p) (V p) (a p) p) ∧
    (∃ C : Set (outside (Y.stabilizer x) s), IsCompact C ∧ C ∈ 𝓝 1) ∧
    ∀ C : Set (outside (Y.stabilizer x) s), IsCompact C → C ∈ 𝓝 1 →
      Tendsto (fun r =>
        ((m.map Subtype.val) (box s (Subtype.val '' C) U r)).toReal /
        ((di.map (AdelicGroupPoints.map F P.I P.H P.i))
          (box s (Subtype.val '' (e '' C)) V r)).toReal)
        (𝓝[>] 0) (𝓝 (∏ p ∈ s, a p))

end Inner
end Enlargement

/-- Existence of the ambient inner form and canonical transport of the
connected stabilizer measure, including nonrational endpoints. -/
def SpecialTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    Nonempty (P.Inner D) ∧ ∀ (Y : P.Inner D) (x : WidePoints P.H), P.Admissible D x →
      IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)) ∧
      ∃! m : Measure (Y.stabilizer x), Y.IsTransport x m

end Langlands.Stabilization.TwistedElliptic

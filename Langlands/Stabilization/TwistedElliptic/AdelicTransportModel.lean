import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerTest
import Langlands.Stabilization.TwistedElliptic.AdelicTransportCharts
import Langlands.Stabilization.TwistedElliptic.InnerGeometricInclusion
import Langlands.Stabilization.TwistedElliptic.TraceDensityCommonRegular
import Langlands.Stabilization.TwistedElliptic.TraceDensityLocalModel
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Descent and simultaneous trace charts for adelic stabilizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic TraceDensity LocalModularCharacter GeometricTransport
  GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R)

private local instance (priority := high) additiveKernel {k E : Type u}
    [CommRing k] [CommRing E] [Algebra k E] (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom J.X.hom] : AddCommMonoid (Additive (lieKernel J E)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup J)).toAddCommMonoid

/-- One identification of the Lie kernels intertwines the differentials
of every ambient representation up to conjugacy. -/
def CompatibleTransport {k : Type u} [CommRing k] [Algebra F k]
    {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom J.X.hom]
    (j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F k)).obj P.H) : Prop :=
  letI := P.connected.isAffineHom
  ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra F E) (_ : IsScalarTower F k E)
    (l : Additive (lieKernel J E) ≃ₗ[E] Additive (lieKernel P.A E)),
    ∀ {n : ℕ} (ρ : MatrixRepresentation P.H (Fin n)),
      ∃ C : (Matrix (Fin n) (Fin n) E)ˣ, ∀ X,
        C.val * ((ρ.pullAlong (algebraBaseMap F k)).restrict j).kernelDifferential E X *
          (C⁻¹).val = (ρ.restrict P.a).kernelDifferential E (l X)

omit [NumberField F] in
private theorem compatible_transport_of_recovery {k E : Type u} [Field k] [Field E]
    [Algebra F k] [Algebra F E] [Algebra k E] [IsScalarTower F k E]
    [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]
    {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom J.X.hom]
    (j : J ⟶ baseChanged F k P.H) (r : baseChanged k E J ≅ baseChanged F E P.A)
    (z : Lie.AffinePoints P.H E)
    (hr : (GroupScheme.baseChange (algebraBaseMap k E)).map j =
      r.hom ≫ comparisonInclusion k (Iso.refl (overClosure P.H)) z P.a) :
    P.CompatibleTransport j := by
  have := P.connected.isAffineHom
  let e := Iso.refl (overClosure P.H)
  obtain ⟨l, w, hl⟩ := recovery_differential e z P.a j r hr
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, l, ?_⟩
  intro n ρ
  have he (x : Geom P.H) : geomIso e x = x := by
    change geomEquiv P.H (rationalPoints.map (𝟙 (overClosure P.H)) ((geomEquiv P.H).symm x)) = x
    exact (geomEquiv P.H).apply_symm_apply x
  obtain ⟨C, hC⟩ := intertwine_tangent P.reductive e ρ ρ 1
    (fun x => by rw [he, inv_one, one_mul, mul_one]) j P.a w
  exact ⟨C, fun X => hC X.toMul (l X).toMul (hl X)⟩

section Field

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {k : Type u} [NontriviallyNormedField k] [CompleteSpace k] [Algebra F k]
  {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom J.X.hom] [IsAffine J.X.left]
  {S T : Subgroup (AdelicGroupPoints F P.H)}

local notation "b" => algebraBaseMap F k
local notation "Aₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F k)) (AdelicPair.A P)

private theorem common_of_transport (j : J ⟶ (GroupScheme.baseChange b).obj P.H)
    (hj : Smooth J.X.hom) (hc : P.CompatibleTransport j)
    (s : AdelicGroupPoints F P.H →* Lie.AffinePoints P.H k)
    (f : Lie.AffinePoints J k ≃ₜ* S) (g : Lie.AffinePoints (Aₖ) k ≃ₜ* T)
    (hf : ∀ x, s (f x).val = modelMap k j x)
    (hg : ∀ x, s (g x).val = P.A.affinePointsTarget P.a (CommAlgCat.of F k)
      (Lie.affineBaseChangeEquiv F k P.A k x)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (_ : Nontrivial E)
      (d : ℕ) (a : (Fin d → k) → S) (c : (Fin d → k) → T) (Q : Matrix (Fin d) (Fin d) E),
      ∀ {n : ℕ} {ρ : MatrixRepresentation P.H (Fin n)}, IsClosedSubgroup ρ →
        HasCommonCharts a c Q (fun x => (ρ.affineMatrix (CommAlgCat.of F k) (s x)).val)
          (fun x => (ρ.affineMatrix (CommAlgCat.of F k) (s x)).val) := by
  let := P.connected.isAffineHom
  let := P.connected.smooth
  have : IsAffineHom (Aₖ).X.hom := by
    change IsAffineHom (Limits.pullback.snd P.A.X.hom b)
    infer_instance
  have : IsAffine (Aₖ).X.left := isAffine_of_isAffineHom (Aₖ).X.hom
  have hA : Smooth (Aₖ).X.hom := by
    change Smooth (Limits.pullback.snd P.A.X.hom b)
    infer_instance
  obtain ⟨E, _, _, _, _, l, hl⟩ := hc
  let u := Lie.kernelBaseChangeLinearEquiv F k P.A E
  obtain ⟨d, a, c, Q, h⟩ := exists_common_regular hj hA f g (l.trans u.symm)
  refine ⟨E, inferInstance, inferInstance, inferInstance, d, a, c, Q, ?_⟩
  intro n ρ hρ
  obtain ⟨C, hC⟩ := hl ρ
  let π := ρ.restrict P.a
  have hp : IsClosedSubgroup π := P.closedA.comp hρ
  have h₁ : (ρ.affineMatrix (CommAlgCat.of F k) (s 1)).val = 1 := by
    rw [map_one, map_one, Units.val_one]
  have hmul (x y) : (ρ.affineMatrix (CommAlgCat.of F k) (s (x * y))).val =
      (ρ.affineMatrix (CommAlgCat.of F k) (s x)).val *
      (ρ.affineMatrix (CommAlgCat.of F k) (s y)).val := by
    rw [map_mul, map_mul, Units.val_mul]
  refine h (ρ := (ρ.pullAlong b).restrict j) (τ := π.pullAlong b) ?_ ?_
    (tangentTrace_pullAlong_nondegenerate π k P.connected hp) C ?_
  · refine ⟨h₁, hmul, fun x => ?_⟩
    dsimp only
    rw [hf, modelMap_matrix]
  · refine ⟨h₁, hmul, fun x => ?_⟩
    dsimp only
    rw [hg, MatrixRepresentation.affineMatrix_pullAlong]
    exact congrArg Units.val (ρ.affineMatrix_restrict P.a _ _).symm
  · intro X
    rw [MatrixRepresentation.kernelDifferential_pullAlong]
    exact (hC X).trans (congrArg (π.kernelDifferential E) (u.apply_symm_apply (l X)).symm)

end Field

variable (x : P.Rep) (p : Place F)

local notation "V" => placeCompletion F p
local notation "K" => AlgebraicClosure F

private theorem charts_of_transport_model
    {J : GroupScheme (Spec (CommRingCat.of V))} [IsAffineHom J.X.hom]
    (j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F V)).obj P.H)
    (hj : Smooth J.X.hom) (hi : IsClosedSubgroup j)
    (hr : (modelMap V j).range = P.stabAt x p)
    (hc : P.CompatibleTransport j) : P.TransportCharts x p := by
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  let := P.reductive.isAffineHom
  let := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.A.X.left := isAffine_of_isAffineHom P.A.X.hom
  obtain ⟨f, hf⟩ := (P.stab_isPlacewise x).atOnly_of_model p j hi hr
  obtain ⟨g, hg⟩ := atOnly_image p P.a P.closedA
  let s := (AdelicGroupPoints.atPlace F P.H p).toMonoidHom
  have hcomp : letI := chartNorm p; CompleteSpace V := by
    let := chartNorm p
    let := (chartField_at p).1
    infer_instance
  cases p with
  | inl w =>
    let := chartNorm (F := F) (.inl w)
    let : CompleteSpace (placeCompletion F (.inl w)) := hcomp
    exact P.common_of_transport (k := placeCompletion F (.inl w)) j hj hc s f g hf hg
  | inr v =>
    let := chartNorm (F := F) (.inr v)
    let : CompleteSpace (placeCompletion F (.inr v)) := hcomp
    exact P.common_of_transport (k := placeCompletion F (.inr v)) j hj hc s f g hf hg

/-- Descend the conjugate of the subgroup and use the recovered
isomorphism on tangent spaces to compare all trace forms. -/
theorem transportCharts : P.TransportCharts x p := by
  let := (placeCompletion.isField F p).toField
  let : CharZero V := charZero_of_injective_algebraMap (algebraMap F V).injective
  let E := AlgebraicClosure V
  let a : K →ₐ[F] E := IsAlgClosed.lift
  let : Algebra K E := a.toRingHom.toAlgebra
  have : IsScalarTower F K E :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := K) (A := E) fun t => (a.commutes t).symm
  let B := baseChanged F V P.H
  let z := Lie.affineMap P.H ((localTest p E).restrictScalars F) x.val
  let e := Iso.refl (overClosure P.H)
  let j₀ := comparisonInclusion V e z P.a
  let b := Lie.affineBaseChangeEquiv F V P.H E
  have he (y : Lie.AffinePoints P.H E) : GeometricTransport.transport e E y = y := by
    let u := Lie.affineBaseChangeEquiv F K P.H E
    change u (u.symm y ≫ 𝟙 _) = y
    rw [Category.comp_id, u.apply_symm_apply]
  have hm (g : Lie.AffinePoints B E) : g ∈ pointImage j₀ ↔ b g ∈ P.geometricStab x p E := by
    have hg := mem_comparisonInclusion V e z P.a g
    rw [he] at hg
    exact hg
  have hs (σ : E ≃ₐ[V] E) (g : Lie.AffinePoints B E) (hg : g ∈ pointImage j₀) :
      Lie.affineMap B σ.toAlgHom g ∈ pointImage j₀ := by
    apply (hm _).mpr
    unfold b B
    rw [Lie.affineBaseChangeEquiv_naturality]
    exact P.geometricStab_stable x p E σ ((hm _).mp hg)
  have := P.reductive.isAffineHom
  have := P.connected.smooth
  have : IsAffineHom B.X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd P.H.X.hom (algebraBaseMap F V)))
  have : Smooth (baseChanged F E P.A).X.hom := inferInstanceAs
    (Smooth (Limits.pullback.snd P.A.X.hom (algebraBaseMap F E)))
  obtain ⟨J, j, r, ha, hj, hc, hr, hpoint⟩ := exists_descent_of_pointImage
    (comparisonInclusion_closed V e z P.closedA) hs
  have : IsAffine J.X.left := ha
  have : IsAffineHom J.X.hom := isAffineHom_of_isAffine _
  refine P.charts_of_transport_model x p j hj hc ?_ (P.compatible_transport_of_recovery j r z hr)
  let v := Lie.affineBaseChangeEquiv F V P.H V
  ext g
  obtain ⟨y, rfl⟩ := v.surjective g
  have hv : v y ∈ (modelMap V j).range ↔
      y ∈ (J.affinePointsTarget j (CommAlgCat.of V V)).range := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, v.injective ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, congrArg v ht⟩
  rw [hv, hpoint, hm, P.mem_stabAt_iff_geometric x p E]
  have hn : b (Lie.affineMap B (Algebra.ofId V E) y) =
      Lie.affineMap P.H (IsScalarTower.toAlgHom F V E) (v y) :=
    Lie.affineBaseChangeEquiv_naturality F V P.H (Algebra.ofId V E) y
  rw [hn]

/-- A family of slice measures comparing all stabilizers in every
closed matrix representation of the ambient group. -/
theorem exists_sliceComparison :
    ∃ dm : ∀ (x : P.Rep) p, Measure (atOnly (P.stab x) p),
      (∀ x p, (dm x p).IsHaarMeasure) ∧
      ∀ (x y : P.Rep) {k : ℕ} {ρ : MatrixRepresentation P.H (Fin k)},
        IsClosedSubgroup ρ → ∀ p, SliceComparison (dm x) (dm y) ρ p :=
  P.exists_sliceComparison_of_charts P.transportCharts

end Langlands.Stabilization.TwistedElliptic.AdelicPair

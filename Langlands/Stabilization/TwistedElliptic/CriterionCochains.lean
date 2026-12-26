import Langlands.Stabilization.TwistedElliptic.CriterionReduction
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof

/-! # Diagonal cochains in the Langlands criterion -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- Coefficient maps commute with the total differential. -/
theorem CoeffComplex.Map.triples_boundary {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {C D : CoeffComplex Γ} (φ : C.Map D) (a : LocallyConstant Γ C.A) (b : C.B) :
    φ.triples (C.boundary (a, b)) = D.boundary (a.map φ.a, φ.b b) := by
  ext <;> simp [CoeffComplex.boundary, triples, φ.actA, φ.actB, φ.squareF, φ.squareG]

theorem CoeffComplex.boundary_mul {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (C : CoeffComplex Γ) (a : LocallyConstant Γ C.A) (b : C.B) :
    C.boundary (1,b) * C.boundary (a,1) = C.boundary (a,b) := by
  rw [← map_mul]
  exact congrArg C.boundary (Prod.ext (one_mul a) (mul_one b))

variable {F : Type u} [Field F] [NumberField F]

namespace Adelic

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- A section on the set of values gives a locally constant lift. -/
theorem exists_lift_cochain (a : LocallyConstant (Gal F) (Classes T)) :
    ∃ b : LocallyConstant (Gal F) (Points T (GeomAdeles F)), b.map (proj T) = a := by
  have hs : Function.Surjective (proj T) := QuotientGroup.mk'_surjective _
  obtain ⟨f, hf⟩ := hs.hasRightInverse
  refine ⟨a.map f, ?_⟩
  ext σ
  exact hf (a σ)

theorem eq_mul_diagonal {x y : Points T (GeomAdeles F)}
    (h : proj T x = proj T y) : ∃ t : Geom T.toGrp, x = y * diagonal T.toGrp t := by
  obtain ⟨t, ht⟩ := (QuotientGroup.eq).mp h.symm
  exact ⟨t, by rw [ht, mul_inv_cancel_left]⟩

theorem proj_eq_of_eq_mul_diagonal {x y : Points T (GeomAdeles F)} {t : Geom T.toGrp}
    (h : x = y * diagonal T.toGrp t) : proj T x = proj T y := by
  rw [h, map_mul, show proj T (diagonal T.toGrp t) = 1 from
    (QuotientGroup.eq_one_iff _).mpr ⟨t, rfl⟩, mul_one]

/-- Choose a geometric factor as a function of the ratio so that it is locally constant. -/
theorem eq_mul_diagonal_cochain {J : Type u} [TopologicalSpace J]
    {x y : J → Points T (GeomAdeles F)} (hx : IsLocallyConstant x)
    (hy : IsLocallyConstant y) (h : ∀ i, proj T (x i) = proj T (y i)) :
    ∃ t : J → Geom T.toGrp, IsLocallyConstant t ∧
      ∀ i, x i = y i * diagonal T.toGrp (t i) := by
  classical
  have he : ∀ a : Points T (GeomAdeles F), ∃ t : Geom T.toGrp,
      a ∈ (diagonal T.toGrp).range → diagonal T.toGrp t = a := by
    intro a
    by_cases ha : a ∈ (diagonal T.toGrp).range
    · obtain ⟨t, ht⟩ := ha
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h' => (ha h').elim⟩
  choose f hf using he
  refine ⟨_, (hy.inv.mul hx).comp f, fun i => ?_⟩
  have hi : (y i)⁻¹ * x i ∈ (diagonal T.toGrp).range := (QuotientGroup.eq).mp (h i).symm
  change x i = y i * diagonal T.toGrp (f ((y i)⁻¹ * x i))
  rw [hf _ hi, mul_inv_cancel_left]

end Adelic

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace TorusResolution

theorem fromAmbient_boundary (v : R.ambient.B) :
    R.fromAmbient.triples (R.ambient.boundary (1,v)) =
      R.tori.adelic.boundary (1,v) := by
  rw [CoeffComplex.Map.triples_boundary]
  have e : (1 : LocallyConstant (Gal F) R.ambient.A).map R.fromAmbient.a = 1 := by
    ext σ
    exact map_one R.fromAmbient.a
  rw [e]
  rfl

theorem ambient_boundary (v : R.ambient.B) :
    ∃ B : R.ambient.cycles, B.val = R.ambient.boundary (1,v) ∧ R.ambient.classOf B = 1 := by
  refine ⟨R.ambient.toCycles (adelicCoefficient.2 R) (1,v), rfl, ?_⟩
  exact (QuotientGroup.eq_one_iff _).mpr ⟨(1,v), rfl⟩

/-- Absorb the degree `-1` torus component of a boundary into the representative
of the ambient class, keeping only a cochain in the stable simply connected torus. -/
theorem classOf_eq_ambient_iff (x : R.tori.classes.cycles) (z : R.AmbientH0) :
    R.tori.classes.classOf x = R.ambientToClasses z ↔
    ∃ (Z : R.ambient.cycles) (a : LocallyConstant (Gal F) R.tori.adelic.A),
      R.ambient.classOf Z = z ∧ x.val = R.tori.projection.triples
        (R.fromAmbient.triples Z.val * R.tori.adelic.boundary (a,1)) := by
  constructor
  · intro h
    obtain ⟨Z, rfl⟩ := QuotientGroup.mk'_surjective R.ambient.boundaries z
    let y := R.tori.projection.cycles (R.fromAmbient.cycles Z)
    change R.tori.classes.classOf x = R.tori.classes.classOf y at h
    obtain ⟨⟨u, v⟩, huv⟩ := (QuotientGroup.eq).mp h.symm
    change R.tori.classes.boundary (u, v) = y.val⁻¹ * x.val at huv
    have hu : ∃ a : LocallyConstant (Gal F) R.tori.adelic.A, a.map R.tori.projection.a = u :=
      exists_lift_cochain R.Ssc u
    have hv : ∃ b : R.ambient.B, R.tori.projection.b b = v :=
      QuotientGroup.mk'_surjective (diagonal R.Tsc.toGrp).range v
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    obtain ⟨B, hB, h1⟩ := ambient_boundary (R := R) b
    refine ⟨Z * B, a, ?_, ?_⟩
    · rw [map_mul, h1, mul_one]
      rfl
    change x.val = R.tori.projection.triples
      (R.fromAmbient.triples (Z.val * B.val) * R.tori.adelic.boundary (a,1))
    rw [hB, map_mul R.fromAmbient.triples, fromAmbient_boundary, mul_assoc]
    erw [R.tori.adelic.boundary_mul a b, map_mul, CoeffComplex.Map.triples_boundary]
    exact (congrArg (fun t => y.val * t) huv |>.trans (mul_inv_cancel_left _ _)).symm
  · rintro ⟨Z, a, rfl, hx⟩
    let y := R.tori.projection.cycles (R.fromAmbient.cycles Z)
    change R.tori.classes.classOf x = R.tori.classes.classOf y
    apply Eq.symm
    apply (QuotientGroup.eq).mpr
    refine ⟨(a.map R.tori.projection.a, R.tori.projection.b 1), ?_⟩
    change _ = y.val⁻¹ * x.val
    rw [hx, map_mul, ← CoeffComplex.Map.triples_boundary]
    exact (inv_mul_cancel_left y.val _).symm

/-- The ambient cycle with the boundary of a stable cochain added. -/
noncomputable def comparisonCycle (Z : R.ambient.cycles) (a : LocallyConstant (Gal F) R.tori.adelic.A) :
    R.tori.adelic.cycles :=
  R.fromAmbient.cycles Z * R.tori.adelic.toCycles (adelicCoefficient.1 R.tori).1 (a,1)

theorem comparisonCycle_fst (Z : R.ambient.cycles) (a : LocallyConstant (Gal F) (WidePoints R.Ssc.toGrp))
    (σ τ : Gal F) : (comparisonCycle Z a).val.1 (σ,τ) =
      action R.Ssc.toGrp σ (a τ) * a σ / a (σ * τ) := by
  exact one_mul (action R.Ssc.toGrp σ (a τ) * a σ / a (σ * τ))

theorem comparisonCycle_snd (Z : R.ambient.cycles) (a : LocallyConstant (Gal F) R.tori.adelic.A)
    (σ : Gal F) : (comparisonCycle Z a).val.2.1 σ =
      (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ) * wideMap R.f (a σ) := by
  change (show R.tori.adelic.B from Z.val.2.1 σ) *
    (R.tori.adelic.f (a σ) * R.tori.adelic.β σ 1 / 1) = _
  rw [map_one, mul_one, div_one]
  rfl

theorem comparisonCycle_third (Z : R.ambient.cycles) (a : LocallyConstant (Gal F) R.tori.adelic.A) :
    (comparisonCycle Z a).val.2.2 = wideMap R.v Z.val.2.2 := by
  change R.fromAmbient.c Z.val.2.2 * R.tori.adelic.g 1 = _
  rw [map_one, mul_one]
  rfl

end TorusResolution

namespace Enlargement.Factorization

variable {D : TwistedInnerForm θ L} {P : Enlargement M R} {x : WidePoints P.H}
  (A : P.Factorization D x)

/-- A comparison with an actual ambient cycle, up to a cochain in the stable
simply connected torus and diagonal geometric points in the three degrees. -/
def DiagonalComparison (z : R.AmbientH0) : Prop :=
  ∃ (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp),
    IsLocallyConstant d ∧ IsLocallyConstant w ∧ A.StableEquation d ∧ A.AmbientEquation w ∧
    ∃ (Z : R.ambient.cycles) (a : LocallyConstant (Gal F) (WidePoints R.Ssc.toGrp))
      (d₀ : Gal F × Gal F → Geom R.Ssc.toGrp) (w₀ : Gal F → Geom R.Tsc.toGrp)
      (v₀ : Geom R.V.toGrp),
      R.ambient.classOf Z = z ∧ IsLocallyConstant d₀ ∧ IsLocallyConstant w₀ ∧
      (∀ σ τ, d (σ,τ) = (action R.Ssc.toGrp σ (a τ) * a σ / a (σ * τ)) *
        diagonal R.Ssc.toGrp (d₀ (σ,τ))) ∧
      (∀ σ, w σ = (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ) * wideMap R.f (a σ) *
        diagonal R.Tsc.toGrp (w₀ σ)) ∧
      wideMap P.v A.t = wideMap R.v Z.val.2.2 * diagonal R.V.toGrp v₀

open TorusResolution

theorem diagonalComparison_of_represents {z : R.AmbientH0}
    (h : A.Represents (R.ambientToClasses z)) : A.DiagonalComparison z := by
  obtain ⟨d, w, hd, hw, hs, ha, hc, h⟩ := h
  obtain ⟨Z, a, hZ, hx⟩ := (classOf_eq_ambient_iff ⟨A.triple d w, hc⟩ z).mp h
  let Y := comparisonCycle Z a
  change A.triple d w = R.tori.projection.triples Y.val at hx
  have hcY : R.tori.adelic.IsCycle Y.val := Y.property
  obtain ⟨d₀, hd₀, ed⟩ := eq_mul_diagonal_cochain R.Ssc hd hcY.1
    (fun p => congrArg (fun t : R.tori.classes.Triples => t.1 p) hx)
  obtain ⟨w₀, hw₀, ew⟩ := eq_mul_diagonal_cochain R.Tsc hw hcY.2.1
    (fun σ => congrArg (fun t : R.tori.classes.Triples => t.2.1 σ) hx)
  obtain ⟨v₀, ev⟩ := eq_mul_diagonal R.V (x := wideMap P.v A.t) (y := Y.val.2.2)
    (congrArg (fun t : R.tori.classes.Triples => t.2.2) hx)
  refine ⟨d, w, hd, hw, hs, ha, Z, a, d₀, w₀, v₀, hZ, hd₀, hw₀, fun σ τ => ?_, fun σ => ?_, ?_⟩
  · rw [← comparisonCycle_fst Z a σ τ]
    exact ed (σ,τ)
  · erw [← comparisonCycle_snd Z a σ]
    exact ew σ
  · rw [← comparisonCycle_third Z a]
    exact ev

/-- The three diagonal equations characterize the ambient image for a fixed
factorization and a specified ambient class. -/
theorem represents_ambient_iff (z : R.AmbientH0) :
    A.Represents (R.ambientToClasses z) ↔ A.DiagonalComparison z := by
  refine ⟨A.diagonalComparison_of_represents, ?_⟩
  rintro ⟨d, w, hd, hw, hs, ha, Z, a, d₀, w₀, v₀, hZ, -, -, ed, ew, ev⟩
  let Y := comparisonCycle Z a
  have e : A.triple d w = R.tori.projection.triples Y.val := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext ⟨σ,τ⟩
      have e := ed σ τ
      rw [← comparisonCycle_fst Z a σ τ] at e
      exact proj_eq_of_eq_mul_diagonal R.Ssc e
    · funext σ
      have e := ew σ
      erw [← comparisonCycle_snd Z a σ] at e
      exact proj_eq_of_eq_mul_diagonal R.Tsc e
    · rw [← comparisonCycle_third Z a] at ev
      exact proj_eq_of_eq_mul_diagonal R.V ev
  have hc : A.triple d w ∈ R.tori.classes.cycles := by
    rw [e]
    exact (R.tori.projection.cycles Y).property
  exact ⟨d, w, hd, hw, hs, ha, hc, (classOf_eq_ambient_iff _ _).mpr ⟨Z, a, hZ, e⟩⟩

end Enlargement.Factorization

/-- Triviality in the cokernel as three equations on geometric adeles, with
locally constant geometric factors and a cycle for the original ambient group. -/
theorem Enlargement.one_mem_obs_iff_diagonal (P : Enlargement M R)
    (D : TwistedInnerForm θ L) (δ : Lie.AffinePoints G 𝔸[F]) :
    1 ∈ P.obs D δ ↔ ∃ x : WidePoints P.H, P.IsTransporter D δ x ∧
      ∃ (A : P.Factorization D x) (z : R.AmbientH0), A.DiagonalComparison z := by
  rw [P.one_mem_obs_iff D δ]
  exact exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun A => exists_congr fun z => A.represents_ambient_iff z

end Langlands.Stabilization.TwistedElliptic

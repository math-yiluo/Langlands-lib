import Langlands.Stabilization.TwistedElliptic.CriterionCover

/-! # Prescribing the ambient representative in the cover reduction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} (P : Enlargement M R)

theorem ambientCover_torus :
    R.tsc ≫ P.ambientCover = R.r ≫ P.incl ≫ P.t := by
  rw [P.incl_spec, ← Category.assoc, R.r_spec, ambientCover, Category.assoc, Category.assoc]

theorem ambientCover_torus_centralizer :
    (torusCentralizer (R.tsc ≫ P.ambientCover)).comap P.ambientCover =
      SubgroupFunctor.range R.tsc := by
  let d := R.dG ≫ P.j
  have : Mono R.dG.hom.hom := R.coverG.isDerivedSubgroup.isRepresentedBy.1
  have : Mono P.j.hom.hom.left := P.closedJ.mono
  have : Mono P.j.hom.hom := Over.mono_of_mono_left _
  have : Mono d.hom.hom := by
    simp only [d, Grp.comp_hom_hom]
    infer_instance
  have hi := R.coverG.isSimplyConnectedCover
  rw [ambientCover, ← Category.assoc R.tsc R.πG]
  rw [SubgroupFunctor.comap_comp R.πG d]
  rw [torusCentralizer_comp_comap_of_mono, hi.isCentralIsogeny.torusCentralizer_comap R.maxTsc.1]
  exact maximalTorusCentralizer F R.CG hi.isSimplyConnected.isSemisimple.isConnectedReductive
    R.Tsc R.tsc R.maxTsc

/-- A lift of a torus point modulo the center belongs to the ambient
simply connected torus, on the given test. -/
theorem mem_torus_of_ambient_lift {U : Over (Spec (CommRingCat.of F))}
    {k : U ⟶ R.CG.X} {s : U ⟶ P.T.toGrp.X}
    (h : (s ≫ P.t.hom.hom) * (k ≫ P.ambientCover.hom.hom)⁻¹ ∈
      (center P.H).carrier U) :
    k ∈ (SubgroupFunctor.range R.tsc).carrier U := by
  rw [← P.ambientCover_torus_centralizer]
  let C := torusCentralizer (R.tsc ≫ P.ambientCover)
  have h₁ : (s ≫ P.t.hom.hom) * (k ≫ P.ambientCover.hom.hom)⁻¹ ∈ C.carrier U := by
    intro V f a
    exact h V f _
  have h₂ : s ≫ P.t.hom.hom ∈ C.carrier U := by
    intro V f a
    rw [P.ambientCover_torus]
    have hc : Commute (f ≫ s) (a ≫ (R.r ≫ P.incl).hom.hom) :=
      mul_comm _ _
    unfold Commute SemiconjBy
    have e := congrArg (fun x => x ≫ P.t.hom.hom) hc.eq
    simpa only [MonObj.mul_comp, Category.assoc, Grp.comp_hom_hom] using e
  change k ≫ P.ambientCover.hom.hom ∈ C.carrier U
  simpa only [inv_mul_cancel_left, inv_inv] using
    (C.carrier U).inv_mem ((C.carrier U).mul_mem ((C.carrier U).inv_mem h₂) h₁)
/-- Toral conjugation preserves a right factor from the covering torus. -/
theorem ambient_conj_mul_torus {t : WidePoints P.T.toGrp} {x y : WidePoints R.CG}
    (hy : LiftedConjugation P.ambientCover (center P.H) (wideMap P.t t) x y)
    (b : WidePoints R.Tsc.toGrp) :
    LiftedConjugation P.ambientCover (center P.H) (wideMap P.t t)
      (x * wideMap R.tsc b) (y * wideMap R.tsc b) := by
  have he := hy.adjust 1 (wideMap R.tsc b) (fun _ _ _ hz => commute_of_mem_center hz _) (by
    intro U p k hk
    rw [wideMap, affinePointsTarget_apply, ← Category.assoc] at hk
    obtain ⟨l, rfl⟩ := SubgroupFunctor.mem_range.mp (P.mem_torus_of_ambient_lift hk)
    have h := congrArg (fun t => t ≫ R.tsc.hom.hom) (mul_comm l (p ≫ b))
    simp only [MonObj.mul_comp] at h
    rw [wideMap, affinePointsTarget_apply, ← Category.assoc]
    exact h)
  simpa only [map_one, inv_one, one_mul, mul_one] using he

namespace Factorization

open Global

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {x : WidePoints P.H}
  (A : P.Factorization D x)

/-- Move a point of the ambient covering torus from the torus component
to the right of the simply connected lift of the transporter. -/
def shift (v : WidePoints R.Tsc.toGrp) : P.Factorization D x := { A with
  X := A.X * wideMap R.tsc v
  t := (wideMap P.incl (wideMap R.r v))⁻¹ * A.t
  point_eq := by
    refine A.point_eq.trans ?_
    rw [map_mul, map_mul, map_inv, ← wideMap_comp R.tsc, P.ambientCover_torus,
      wideMap_comp R.r, wideMap_comp P.incl]
    group }

/-- The shift divides the ambient defect by the Galois boundary of `v`. -/
theorem ambientEquation_shift (v : WidePoints R.Tsc.toGrp)
    {w w' : Gal F → WidePoints R.Tsc.toGrp} (hw : A.AmbientEquation w)
    (he : ∀ σ, w σ * v = action R.Tsc.toGrp σ v * w' σ) :
    (A.shift v).AmbientEquation w' := by
  intro σ
  obtain ⟨y, u, hy, hu, h⟩ := hw σ
  refine ⟨(wideMap R.tsc v)⁻¹ * y * wideMap R.tsc v,
    u * wideMap R.tsc (action R.Tsc.toGrp σ v), ?_, ?_, ?_⟩
  · change LiftedConjugation _ _ (wideMap P.t ((wideMap P.incl (wideMap R.r v))⁻¹ * A.t))
      (diagonal R.CG (A.U σ)) _
    rw [map_mul, map_inv, ← wideMap_comp P.incl, ← wideMap_comp R.r,
      ← P.ambientCover_torus, wideMap_comp]
    exact P.adjust_ambient_conj hy _
  · change LiftedConjugation _ _ (A.residual σ)
      (action R.CG σ (A.X * wideMap R.tsc v)) _
    rw [map_mul, action_wideMap, A.residual_eq hw σ]
    rw [A.residual_eq hw σ] at hu
    exact P.ambient_conj_mul_torus hu _
  · change A.X * wideMap R.tsc v * _ = wideMap R.lift (A.k σ) * _ * _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right, h, mul_assoc, ← map_mul,
      he, map_mul, ← mul_assoc, mul_assoc (wideMap R.lift _)]

/-- Two ambient cycles representing the same class differ by a single
point of the covering torus. -/
theorem exists_ambient_boundary {Z Z' : R.ambient.cycles}
    (h : R.ambient.classOf Z = R.ambient.classOf Z') :
    ∃ v : WidePoints R.Tsc.toGrp,
      (∀ σ, (show WidePoints R.Tsc.toGrp from Z'.val.2.1 σ) * v =
        action R.Tsc.toGrp σ v * (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ)) ∧
      (show WidePoints R.T.toGrp from Z'.val.2.2) =
        wideMap R.r v * (show WidePoints R.T.toGrp from Z.val.2.2) := by
  obtain ⟨⟨a, v⟩, hv⟩ := (QuotientGroup.eq).mp h
  change R.ambient.boundary (a, v) = Z.val⁻¹ * Z'.val at hv
  have hv' := (inv_mul_eq_iff_eq_mul.mp hv.symm)
  refine ⟨v, ?_, ?_⟩
  · intro σ
    have e := congrArg (fun p : R.ambient.Triples => p.2.1 σ) hv'
    change Z'.val.2.1 σ = Z.val.2.1 σ * (1 * R.ambient.β σ v / v) at e
    change Z'.val.2.1 σ * v = R.ambient.β σ v * Z.val.2.1 σ
    rw [e, one_mul, mul_assoc, div_mul_cancel, mul_comm]
  · have e := congrArg (fun p : R.ambient.Triples => p.2.2) hv'
    rw [mul_comm]
    exact e

/-- Prescribe an actual ambient cycle while normalizing the two defects
at the same transporter. -/
theorem exists_prescribedReduction (Z : R.ambient.cycles)
    (hA : A.Represents (R.ambientToClasses (R.ambient.classOf Z))) :
    ∃ (B : P.Factorization D x) (C : B.CoverReduction (R.ambient.classOf Z)), C.Z = Z := by
  obtain ⟨B, hB, -⟩ := A.exists_hasDiagonalDefects hA
  obtain ⟨C⟩ := (B.hasDiagonalDefects_iff_coverReduction _).mp hB
  obtain ⟨v, hw, ht⟩ := exists_ambient_boundary C.class_eq.symm
  refine ⟨B.shift v, ⟨Z, C.d₀, C.w₀, C.t₀, C.a, rfl, C.d_cont, C.w_cont,
    C.stable, B.ambientEquation_shift v C.ambient ?_, ?_⟩, rfl⟩
  · intro σ
    rw [mul_right_comm, hw, mul_assoc]
  · change (wideMap P.incl (wideMap R.r v))⁻¹ * B.t = _
    rw [C.torus, ht, map_mul, map_mul]
    rw [mul_assoc (wideMap P.incl _), mul_left_comm, inv_mul_cancel_left, map_mul]

end Factorization

end Langlands.Stabilization.TwistedElliptic.Enlargement

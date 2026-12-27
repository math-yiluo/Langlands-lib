import Langlands.TraceFormula.GeometricKernel.GradedDilation
import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Langlands.GroupScheme.Rational.TorusWeightLie

/-! # Natural graded coordinates on the points of a dynamic unipotent subgroup -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RelativeRoot GroupScheme.Dynamic.GradedCoordinates GroupScheme.Corepresented

variable {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

/-- The dynamic unipotent subgroup on a test algebra. -/
abbrev radicalPoints (A : CommAlgCat (CommRingCat.of k)) : Subgroup (G.affinePoints A) :=
  (Dynamic.unipotent χ).carrier ((algSpec (CommRingCat.of k)).obj (op A))

variable [IsAffine G.X.left]

/-- The algebra of the positive cyclic weight cut for conjugation by `χ`. -/
abbrev radicalAlgebra := AffineCoordinates.algebra G ⧸
  weightIdeal (AffineCoordinates.corepresentation G) (cocharModelAction G χ)
    (Corepresented.cyclicTail (idExponent (k := k)) 1)

abbrev radicalActionOnCut := weightAction (AffineCoordinates.corepresentation G)
  (cocharModelAction G χ) (Corepresented.cyclicTail (idExponent (k := k)) 1)

/-- A choice of free positive homogeneous coordinates. -/
structure RadicalCoordinates where
  n : ℕ
  d : Fin n → ℕ
  x : Fin n → radicalAlgebra χ
  pos : ∀ i, 0 < d i
  hom : ∀ i, IsHomogeneous (unipotentCorep G χ) (radicalActionOnCut χ)
    (d i • idExponent (k := k)) (x i)
  bij : Function.Bijective (aeval x : MvPolynomial (Fin n) k →ₐ[k] radicalAlgebra χ)

namespace RadicalCoordinates

theorem nonempty [IsAffineHom G.X.hom] (hs : Smooth G.X.hom) :
    Nonempty (RadicalCoordinates χ) := by
  have : Smooth G.X.hom := hs
  have := isAffineHom_affineCoordinates G
  have := AffineCoordinates.formallySmooth_algebra G hs
  have := AffineCoordinates.finiteType_algebra G hs
  obtain ⟨n,d,x,hd,-,hx,hbij⟩ := exists_aeval_bijective_cyclicTail
    (AffineCoordinates.corepresentation G) (cocharModelAction G χ) (idExponent_ne_zero (k := k)) 1
  exact ⟨⟨n,d,x,hd,hx,hbij⟩⟩

variable {χ} (C : RadicalCoordinates χ)
  (A : CommAlgCat (CommRingCat.of k))

variable [Smooth G.X.hom] [IsAffineHom G.X.hom]

/-- Identification of the dynamic subgroup with its cut in the affine model. -/
def cut (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (A : CommAlgCat (CommRingCat.of k)) : radicalPoints χ A ≃ (unipotentCut G χ).obj A :=
  (modelPointEquiv G A).toEquiv.subtypeEquiv (fun x => mem_unipotent_iff_modelPoint G χ x)

/-- Coordinates on algebra points of the cut. -/
def onCut : (unipotentCut G χ).obj A ≃ (Fin C.n → A) :=
  Equiv.ofBijective (fun u i => coord (unipotentCorep G χ) u (C.x i))
    ⟨fun _ _ h => coord_eq_of_apply_eq (unipotentCorep G χ) C.bij.2 (congrFun h),
      fun v => by
        obtain ⟨u, hu⟩ := exists_coord_eq (unipotentCorep G χ) C.bij (A := A) v
        exact ⟨u, funext hu⟩⟩

/-- Coordinate map on the actual subgroup. -/
def chart : radicalPoints χ A ≃ (Fin C.n → A) := (cut χ A).trans (C.onCut A)

theorem chart_apply (u : radicalPoints χ A) (i : Fin C.n) :
    C.chart A u i = coord (unipotentCorep G χ) (cut χ A u) (C.x i) := rfl

theorem chart_natural {A B : CommAlgCat (CommRingCat.of k)} (f : A ⟶ B)
    (u : radicalPoints χ A) (v : radicalPoints χ B) (hv : v.val = G.affinePointMap f u.val) :
    C.chart B v = fun i => f.hom (C.chart A u i) := by
  have h : cut χ B v = (unipotentCut G χ).map f (cut χ A u) := by
    apply Subtype.ext
    change modelPoint G B v.val = (AffineCoordinates.functor G).map f (modelPoint G A u.val)
    rw [hv, GroupScheme.affinePointMap_apply, modelPoint_naturality]
  funext i
  rw [chart_apply, h, coord_map]
  rfl

theorem symm_natural {A B : CommAlgCat (CommRingCat.of k)} (f : A ⟶ B) (x : Fin C.n → A) :
    ((C.chart B).symm (fun i => f.hom (x i))).val = G.affinePointMap f ((C.chart A).symm x).val := by
  let u := (C.chart A).symm x
  let v : radicalPoints χ B := ⟨G.affinePointMap f u.val, (Dynamic.unipotent χ).comp_mem _ u.2⟩
  have h := C.chart_natural f u v rfl
  dsimp only [u] at h
  simp only [Equiv.apply_symm_apply] at h
  rw [← h, Equiv.symm_apply_apply]

variable [TopologicalSpace A] [IsTopologicalRing A]

omit [IsTopologicalRing A] in
theorem continuous_chart :
    letI := G.affinePointsTopologicalSpace A
    Continuous (C.chart A) := by
  let _ := G.affinePointsTopologicalSpace A
  apply continuous_pi
  intro i
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (C.x i)
  simp only [chart_apply, ← hb]
  exact (continuous_coord_modelPoint G A b).comp continuous_subtype_val

theorem continuous_symm :
    letI := G.affinePointsTopologicalSpace A
    Continuous (C.chart A).symm := by
  let _ := G.affinePointsTopologicalSpace A
  suffices Continuous (fun x => (modelPointEquiv G A).symm ((C.onCut A).symm x).val) from
    this.subtype_mk _
  apply continuous_modelPointEquiv_symm
  intro b
  obtain ⟨p,hp⟩ := C.bij.2 (Ideal.Quotient.mk _ b)
  have he : (fun v => coord (AffineCoordinates.corepresentation G)
      ((C.onCut A).symm v).val b) = fun v => aeval v p := by
    funext v
    rw [← coord_cut_mk, ← hp, comp_aeval_apply]
    exact congrArg (fun x : Fin C.n → A => aeval x p) ((C.onCut A).apply_symm_apply v)
  rw [he]
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

/-- Coordinate homeomorphism for the topology induced by the ambient affine group. -/
def homeomorph :
    letI := G.affinePointsTopologicalSpace A
    radicalPoints χ A ≃ₜ (Fin C.n → A) :=
  letI := G.affinePointsTopologicalSpace A
  ⟨C.chart A, C.continuous_chart A, C.continuous_symm A⟩

end RadicalCoordinates
end Langlands.TraceFormula.GeometricKernel

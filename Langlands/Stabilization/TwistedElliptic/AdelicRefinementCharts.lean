import Langlands.Stabilization.TwistedElliptic.AdelicAdaptedComparison
import Langlands.Stabilization.TwistedElliptic.AdelicTubeCancellation

/-! # Charts on the adelic stabilizers supported at one place -/

noncomputable section

open CategoryTheory AlgebraicGeometry Metric Filter Topology
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.Lie Global Adelic AdelicGroupPoints TraceDensity
  Global.LocalModularCharacter

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

attribute [local instance] identityChartPointsTopology identityChartPointsTopologicalGroup
  chartLieKernelCommGroup chartLieKernelModule kernelAddCommMonoid

variable {F : Type u} [Field F] [NumberField F]
  {B H I G : GroupScheme (Spec (CommRingCat.of F))}
  {K : Type u} [NontriviallyNormedField K] [Algebra F K] {n m : ℕ}

namespace TraceDensity

/-- The matrix map used to evaluate the trace density at a field-valued
projection of the adeles. -/
def projectedMatrix (f : 𝔸[F] →ₐ[F] K) (ρ : MatrixRepresentation H (Fin n)) :
    AdelicGroupPoints F H → Matrix (Fin n) (Fin n) K :=
  fun x => (ρ.affineMatrix (CommAlgCat.of F K) (Lie.affineMap H f x)).val

theorem projectedMatrix_one (f : 𝔸[F] →ₐ[F] K) (ρ : MatrixRepresentation H (Fin n)) :
    projectedMatrix f ρ 1 = 1 := by
  unfold projectedMatrix
  rw [map_one, map_one]
  rfl

theorem projectedMatrix_mul (f : 𝔸[F] →ₐ[F] K) (ρ : MatrixRepresentation H (Fin n))
    (x y : AdelicGroupPoints F H) : projectedMatrix f ρ (x*y) =
      projectedMatrix f ρ x * projectedMatrix f ρ y := by
  unfold projectedMatrix
  rw [map_mul, map_mul]
  rfl

theorem projectedMatrix_map (f : 𝔸[F] →ₐ[F] K) (ρ : MatrixRepresentation H (Fin n))
    (i : B ⟶ H) (x : AdelicGroupPoints F B) :
    projectedMatrix f ρ (AdelicGroupPoints.map F B H i x) =
      ((ρ.restrict i).affineMatrix (CommAlgCat.of F K) (Lie.affineMap B f x)).val := by
  unfold projectedMatrix
  rw [MatrixRepresentation.affineMatrix_restrict, affineMap_apply, affineMap_apply,
    AdelicGroupPoints.map_apply, affinePointsTarget_apply, Category.assoc]

def atOnlyMap (i : B ⟶ H) {S : Subgroup (AdelicGroupPoints F B)}
    {T : Subgroup (AdelicGroupPoints F H)} (p : Place F)
    (h : S ≤ T.comap (AdelicGroupPoints.map F B H i).toMonoidHom) : atOnly S p →ₜ* atOnly T p :=
  let φ := AdelicGroupPoints.map F B H i
  have hm (x : atOnly S p) : φ x.val ∈ atOnly T p := by
    obtain ⟨hs,hx⟩ := (mem_atOnly _ _ _).mp x.property
    refine (mem_atOnly _ _ _).mpr ⟨h hs, fun q hq => ?_⟩
    rw [atPlace_map, hx q hq, map_one]
  { toFun := fun x => ⟨φ x.val, hm x⟩
    map_one' := Subtype.ext (map_one φ)
    map_mul' := fun x y => Subtype.ext (map_mul φ x.val y.val)
    continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- Insertion as an adele trivial off the selected place. -/
def singlePoint (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left] (p : Place F) :
    PlaceGroupPoints F H p →ₜ* atOnly (⊤ : Subgroup (AdelicGroupPoints F H)) p where
  toFun x := ⟨ofPlace F H p x, (mem_atOnly _ _ _).mpr
    ⟨Subgroup.mem_top _,fun q hq => atPlace_ofPlace_of_ne F H p q hq x⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y => Subtype.ext (map_mul (ofPlace F H p) x y)
  continuous_toFun := (continuous_ofPlace F H p).subtype_mk _

end TraceDensity

namespace AdelicPair

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}
  {P : AdelicPair R} {Q : AdelicPair S}

/-- Local models are realized on the subgroup of adeles supported at `p`. -/
def ModelsAt (P : AdelicPair R) (p : Place F) (f : 𝔸[F] →ₐ[F] K) : Prop :=
  ∀ (x : P.Rep) (U : P.LocalModel x f),
    ∃ e : Lie.AffinePoints U.J K ≃ₜ* atOnly (P.stab x) p,
      ∀ y, Lie.affineMap P.H f (e y).val = modelMap K U.j y

namespace Refinement

variable (r : Q.Refinement P) {p : Place F} {f : 𝔸[F] →ₐ[F] K}
  [IsAffineHom Q.H.X.hom] [IsAffineHom P.H.X.hom] [IsAffineHom r.K.toGrp.X.hom]
  [IsAffine Q.H.X.left] [IsAffine r.K.toGrp.X.left]
  [CompleteSpace K] [CharZero K]

set_option quotPrecheck false in
local notation "D" => atOnly (⊤ : Subgroup (AdelicGroupPoints F r.K.toGrp)) p
set_option quotPrecheck false in
local notation "a" => AdelicGroupPoints.map F r.K.toGrp Q.H r.k

private theorem local_charts (hQ : Q.ModelsAt p f) (hP : P.ModelsAt p f)
    (s : Lie.AffinePoints r.K.toGrp K →ₜ* (D))
    (hs : ∀ y, Lie.affineMap r.K.toGrp f (s y).val = y)
    (ρ : MatrixRepresentation Q.H (Fin n)) (τ : MatrixRepresentation P.H (Fin m))
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ)
    (x : Q.Rep) (V : P.LocalModel (r.rep x) f) [IsAffineHom V.J.X.hom] {k d : ℕ}
    (z : RegularParameters r.K.toGrp K k) (v : RegularParameters V.J K d) :
    ∃ (c : Chart (atOnly (Q.stab x) p) (projectedMatrix f ρ) (k+d))
      (b : Chart (atOnly (P.stab (r.rep x)) p) (projectedMatrix f τ) d),
      c.gram.det ≠ 0 ∧ b.gram.det ≠ 0 ∧ AdaptedTangents r.k r.π V.j ρ τ z v c.tangent b.tangent ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), LocalSlice r.k r.π (c.param '' ball 0 t) (b.param '' ball 0 t)
        ((s ∘ z.param) '' ball 0 t) := by
  obtain ⟨U⟩ := Q.nonempty_localModel x f
  have := U.reductive.isAffineHom
  have := U.reductive.smooth
  have : IsAffine U.J.X.left := isAffine_of_isAffineHom U.J.X.hom
  have : IsAffine V.J.X.left := isAffine_of_isAffineHom V.J.X.hom
  obtain ⟨e,⟨u⟩⟩ := exists_regularParameters U.J K U.reductive.smooth
  obtain ⟨l,hl⟩ := hQ x U
  obtain ⟨t,ht⟩ := hP (r.rep x) V
  let g := atOnlyMap r.π p (r.stab_comap x).le
  have hker : ⊤ ≤ (Q.stab x).comap (a).toMonoidHom := by
    intro y _
    change (a) y ∈ Q.stab x
    rw [r.stab_comap, Subgroup.mem_comap]
    change r.proj ((a) y) ∈ P.stab (r.rep x)
    rw [r.ambient.map_kernel]
    exact Subgroup.one_mem _
  let w := (atOnlyMap r.k p hker).comp s
  have hi : Function.Injective (a).toMonoidHom := by
    have := r.ambient.1.mono_overHom
    intro y y' h
    exact (cancel_mono r.k.hom.hom).mp h
  obtain ⟨c,b,hc,hb,had,hsl⟩ := exists_adaptedModelCharts r.ambient r.torus U.reductive V.reductive
    U.closed V.closed (r.modelLie_preimage x f U V) z u v ρ τ hρ hτ (projectedMatrix_one f ρ)
    (projectedMatrix_mul f ρ) (projectedMatrix_one f τ) (projectedMatrix_mul f τ)
    (a).toMonoidHom r.proj.toMonoidHom hi r.ambient.map_kernel g (fun _ => rfl)
    (fun y => (s y).val) w (fun _ => rfl) l t
    (fun y => by unfold projectedMatrix; rw [hl]) (fun y => by unfold projectedMatrix; rw [ht])
    (fun y => by
      change projectedMatrix f ρ ((a) (s y).val) = _
      rw [projectedMatrix_map, hs])
    (fun y => by
      change projectedMatrix f τ (r.proj (l y).val) = _
      rw [projectedMatrix_map, hl])
  refine ⟨c,b,hc,hb,had,?_⟩
  filter_upwards [hsl] with t ht
  unfold LocalSlice
  simpa only [Set.image_image, Function.comp_apply] using ht

local notation "E" => K ⊗[F] AlgebraicClosure F

private local instance (priority := high) additiveKernel {k L : Type u} [Field k]
    [CommRing L] [Algebra k L] (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom] :
    AddCommMonoid (Additive (lieKernel H L)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup H)).toAddCommMonoid

omit [IsAffineHom Q.H.X.hom] [IsAffineHom r.K.toGrp.X.hom]
    [IsAffine Q.H.X.left] [IsAffine r.K.toGrp.X.left] [CompleteSpace K] [CharZero K] in
private theorem comparison (x y : Q.Rep) (V : P.LocalModel (r.rep x) f)
    (W : P.LocalModel (r.rep y) f) [IsAffineHom V.J.X.hom] [IsAffineHom W.J.X.hom] :
    ∃ e : Additive (lieKernel W.J (E)) ≃ₗ[E] Additive (lieKernel V.J (E)),
      ∀ t, adjoint P.H (E) (((Q.modelPoint x f)⁻¹ * Q.modelPoint y f) ≫ r.π.hom.hom)
        (modelLie W.j (E) t) = modelLie V.j (E) (e t) := by
  have := P.connected.isAffineHom
  let e := (modelUntwist W.e).trans (modelUntwist V.e).symm
  refine ⟨e, fun t => ?_⟩
  have he : adjoint P.H (E) (P.modelPoint (r.rep y) f) (modelLie W.j (E) t) =
      adjoint P.H (E) (P.modelPoint (r.rep x) f) (modelLie V.j (E) (e t)) := by
    rw [modelLie_untwist _ W.e W.compare, modelLie_untwist _ V.e V.compare]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [MonObj.mul_comp, GrpObj.inv_comp, modelPoint_rep, modelPoint_rep,
    map_mul, Module.End.mul_apply, he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply]

/-- The two stabilizers admit compatible charts with a common kernel slice
and equal relative densities on the source and quotient. -/
theorem compatibleSlices (hQ : Q.ModelsAt p f) (hP : P.ModelsAt p f)
    (s : Lie.AffinePoints r.K.toGrp K →ₜ* (D))
    (hs : ∀ y, Lie.affineMap r.K.toGrp f (s y).val = y)
    (ρ : MatrixRepresentation Q.H (Fin n)) (τ : MatrixRepresentation P.H (Fin m))
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ)
    (x y : Q.Rep) (q : ℕ) :
    CompatibleSlices r.k r.π (Q.stab x) (Q.stab y) (P.stab (r.rep x)) (P.stab (r.rep y)) p
      (projectedMatrix f ρ) (projectedMatrix f τ) q := by
  obtain ⟨V⟩ := P.nonempty_localModel (r.rep x) f
  obtain ⟨W⟩ := P.nonempty_localModel (r.rep y) f
  have := V.reductive.isAffineHom
  have := V.reductive.smooth
  have := W.reductive.isAffineHom
  have := W.reductive.smooth
  have : IsAffine V.J.X.left := isAffine_of_isAffineHom V.J.X.hom
  have : IsAffine W.J.X.left := isAffine_of_isAffineHom W.J.X.hom
  have ht := r.torus.isConnectedReductive_of_fieldSplitting.smooth
  obtain ⟨k,⟨z⟩⟩ := exists_regularParameters r.K.toGrp K ht
  obtain ⟨d,⟨v⟩⟩ := exists_regularParameters V.J K V.reductive.smooth
  obtain ⟨d',⟨w⟩⟩ := exists_regularParameters W.J K W.reductive.smooth
  obtain ⟨e,he⟩ := r.comparison x y V W
  obtain rfl := w.dim_eq v e
  obtain ⟨c,b,hc,hb,hu,hsl⟩ := r.local_charts hQ hP s hs ρ τ hρ hτ x V z v
  obtain ⟨c',b',hc',hb',hu',hsl'⟩ := r.local_charts hQ hP s hs ρ τ hρ hτ y W z w
  obtain ⟨A,L,hA,hL⟩ := hu'.related hu r.ambient r.torus
    ((Q.modelPoint x f)⁻¹ * Q.modelPoint y f) e he
  refine ⟨_,_,c,c',b,b',hc,hc',hb,hb', Chart.density_mul_of_kernelBlock hA hL q, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsl, hsl'] with t hpos h₁ h₂
  refine ⟨(s ∘ z.param) '' ball 0 t, ⟨0, mem_ball_self (show 0 < t from hpos), ?_⟩, h₁, h₂⟩
  rw [Function.comp_apply, z.origin, map_one]

end Refinement
end AdelicPair
end Langlands.Stabilization.TwistedElliptic

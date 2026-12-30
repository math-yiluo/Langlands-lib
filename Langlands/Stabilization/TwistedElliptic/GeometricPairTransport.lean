import Langlands.Stabilization.TwistedElliptic.AmbientPairInput
import Langlands.Stabilization.TwistedElliptic.MovingPair
import Langlands.Stabilization.TwistedElliptic.ToralCorrectionProof

/-! # Geometric comparison of two-term complexes of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] {A B A' B' : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace PairLift

variable {f : A.toGrp ⟶ B.toGrp} {g : A'.toGrp ⟶ B'.toGrp} (L : PairLift f g)

/-- The same lift corrects equivariance on the first term. -/
theorem first_defect (hA : IsTorus A.toGrp) (σ : Gal F) (x : Geom A.toGrp) :
    σ • atGeom L.a.hom x = atGeom L.a.hom (σ • x) * atGeom (L.Z σ) (onPoints f (σ • x)) := by
  obtain ⟨n, hn, hk⟩ := L.bounded
  obtain ⟨y, rfl⟩ := geom_divisible hA hn x
  have h : onPoints g (σ • atGeom L.a.hom y /
      (atGeom L.a.hom (σ • y) * atGeom (L.Z σ) (onPoints f (σ • y)))) = 1 := by
    rw [map_div, div_eq_one, onPoints_smul, ← L.square, map_mul, ← L.square,
      onPoints_smul, L.defect]
  have he := hk _ h
  rw [div_pow, div_eq_one, mul_pow] at he
  simpa only [atGeom, map_pow, smul_pow'] using he

/-- The lift satisfies the cocycle identity because its failure to do so
would be a homomorphism from a divisible group into a group of bounded exponent. -/
theorem cocycle (hB : IsTorus B.toGrp) (σ τ : Gal F) (x : Geom B.toGrp) :
    σ • atGeom (L.Z τ) (τ • x) = atGeom (L.Z (σ * τ)) ((σ * τ) • x) /
      atGeom (L.Z σ) ((σ * τ) • x) := by
  obtain ⟨n, hn, hk⟩ := L.bounded
  obtain ⟨y, rfl⟩ := geom_divisible hB hn x
  have h : onPoints g ((σ • atGeom (L.Z τ) (τ • y)) /
      (atGeom (L.Z (σ * τ)) ((σ * τ) • y) / atGeom (L.Z σ) ((σ * τ) • y))) = 1 := by
    have e := L.defect (σ * τ) y
    rw [mul_smul, L.defect τ, smul_mul', L.defect σ, ← mul_smul σ τ y, mul_assoc] at e
    rw [map_div, div_eq_one, onPoints_smul, map_div, eq_div_iff_mul_eq', mul_comm]
    exact mul_left_cancel e
  have he := hk _ h
  rw [div_pow, div_eq_one, div_pow] at he
  simpa only [atGeom, map_pow, smul_pow'] using he

variable [NumberField F]

/-- Apply a geometric morphism to adelic classes. -/
def onClasses (t : overClosure A.toGrp ⟶ overClosure A'.toGrp) : Classes A →* Classes A' :=
  let m : Points A (GeomAdeles F) →* Points A' (GeomAdeles F) :=
    { toFun := atWide t
      map_one' := by simp only [atWide, map_one, MonObj.one_comp]
      map_mul' := by intros; simp only [atWide, map_mul, MonObj.mul_comp] }
  QuotientGroup.map _ _ m (by
    rintro _ ⟨x, rfl⟩
    exact atWide_diagonal_mem t x)

/-- A square of geometric points induces a square of adelic classes. -/
theorem classes_square (hA : IsTorus A.toGrp) (hB' : IsTorus B'.toGrp)
    (s : overClosure A.toGrp ⟶ overClosure A'.toGrp)
    (t : overClosure B.toGrp ⟶ overClosure B'.toGrp)
    (h : ∀ x, atGeom t (onPoints f x) = onPoints g (atGeom s x)) (x : Classes A) :
    onClasses t (classMap f x) = classMap g (onClasses s x) := by
  have he : (bc).map f ≫ t = s ≫ (bc).map g := by
    apply hom_ext_geom_torus hA hB'
    intro y
    simpa only [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom] using h y
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change proj B' (atWide t (wideMap f y)) = proj B' (wideMap g (atWide s y))
    rw [← atWide_baseChange, ← atWide_baseChange, ← atWide_comp, he, atWide_comp]

/-- The pair in degrees minus two and minus one. -/
def complex (f : A.toGrp ⟶ B.toGrp) : CoeffComplex (Gal F) where
  A := Classes A
  B := Classes B
  C := PUnit.{u+1}
  α := classAction A
  β := classAction B
  «γ» := 1
  f := classMap f
  g := 1
  naturalF := classMap_action f
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

local instance trivialC : Subsingleton (complex f).C := inferInstanceAs (Subsingleton PUnit.{u+1})

/-- The correction is applied after the action on the source. -/
def correction (σ : Gal F) : Classes B →* Classes A' :=
  (onClasses (L.Z σ)).comp (classAction B σ)

theorem lc_correction (hB : IsTorus B.toGrp) (y : Classes B) :
    IsLocallyConstant fun σ => L.correction σ y := by
  induction y using QuotientGroup.induction_on with
  | _ y =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [L.lc.eventually_eq σ,
      (AdelicCoefficient.isLocallyConstant_points B hB y).eventually_eq σ] with τ hτ hy
    change proj A' (atWide (L.Z τ) (action B.toGrp τ y)) =
      proj A' (atWide (L.Z σ) (action B.toGrp σ y))
    change action B.toGrp τ y = action B.toGrp σ y at hy
    rw [hy, hτ]

theorem act_first (hA : IsTorus A.toGrp) (hA' : IsTorus A'.toGrp)
    (σ : Gal F) (x : Classes A) :
    classAction A' σ (onClasses L.a.hom x) =
      onClasses L.a.hom (classAction A σ x) * L.correction σ (classMap f x) := by
  let t := L.a.hom * ((bc).map f ≫ L.Z σ)
  have h (x : Geom A.toGrp) : atGeom t (σ • x) = σ • atGeom L.a.hom x := by
    rw [L.first_defect hA]
    simp only [t, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]
  unfold correction
  rw [MonoidHom.comp_apply, ← classMap_action]
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change proj A' (action A'.toGrp σ (atWide L.a.hom x)) =
      proj A' (atWide L.a.hom (action A.toGrp σ x)) *
        proj A' (atWide (L.Z σ) (wideMap f (action A.toGrp σ x)))
    rw [action_atWide_of_geom hA hA' σ L.a.hom t h]
    simp only [t, atWide_mul, atWide_comp, atWide_baseChange, map_mul]

theorem act_second (hB : IsTorus B.toGrp) (hB' : IsTorus B'.toGrp)
    (σ : Gal F) (x : Classes B) :
    classAction B' σ (onClasses L.b.hom x) =
      onClasses L.b.hom (classAction B σ x) * classMap g (L.correction σ x) := by
  let t := L.b.hom * (L.Z σ ≫ (bc).map g)
  have h (x : Geom B.toGrp) : atGeom t (σ • x) = σ • atGeom L.b.hom x := by
    rw [L.defect]
    simp only [t, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change proj B' (action B'.toGrp σ (atWide L.b.hom x)) =
      proj B' (atWide L.b.hom (action B.toGrp σ x)) *
        proj B' (wideMap g (atWide (L.Z σ) (action B.toGrp σ x)))
    rw [action_atWide_of_geom hB hB' σ L.b.hom t h]
    simp only [t, atWide_mul, atWide_comp, atWide_baseChange, map_mul]

theorem act_correction (hB : IsTorus B.toGrp) (hA' : IsTorus A'.toGrp)
    (σ τ : Gal F) (x : Classes B) :
    classAction A' σ (L.correction τ x) = L.correction (σ * τ) x /
      L.correction σ (classAction B τ x) := by
  let t := L.Z (σ * τ) / L.Z σ
  have h (y : Geom B.toGrp) : atGeom t (σ • y) = σ • atGeom (L.Z τ) y := by
    obtain ⟨z, rfl⟩ := (MulAction.bijective τ).surjective y
    rw [L.cocycle hB]
    simp only [t, atGeom_div, mul_smul]
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change proj A' (action A'.toGrp σ (atWide (L.Z τ) (action B.toGrp τ x))) =
      proj A' (atWide (L.Z (σ * τ)) (action B.toGrp (σ * τ) x)) /
        proj A' (atWide (L.Z σ) (action B.toGrp σ (action B.toGrp τ x)))
    rw [action_atWide_of_geom hB hA' σ (L.Z τ) t h, map_mul (action B.toGrp)]
    simp only [t, atWide_div, map_div]
    rfl

/-- The induced transport on the two adelic class complexes. -/
def transport (hA : IsTorus A.toGrp) (hB : IsTorus B.toGrp)
    (hA' : IsTorus A'.toGrp) (hB' : IsTorus B'.toGrp) :
    (complex f).Transport (complex g) where
  a := onClasses L.a.hom
  b := onClasses L.b.hom
  c := 1
  squareF := classes_square hA hB' L.a.hom L.b.hom L.square
  squareG _ := Subsingleton.elim _ _
  U := L.correction
  V _ := 1
  W _ _ := 1
  lcU := L.lc_correction hB
  lcV _ := IsLocallyConstant.const _
  lcW _ := IsLocallyConstant.const _
  actA := L.act_first hA hA'
  actB σ y := by
    simp only [MonoidHom.one_apply, mul_one]
    exact L.act_second hB hB' σ y
  actC _ _ := Subsingleton.elim _ _
  actU σ τ y := by
    simp only [MonoidHom.one_apply, one_mul]
    exact L.act_correction hB hA' σ τ y
  actV _ _ _ := by simp
  actW _ _ _ _ := by simp

variable {I G J H : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}

/-- A compatible pair of geometric lifts compares the two projections. -/
def comparison (P : R.MovingPair) (P' : S.MovingPair) (M : PairLift R.r S.r)
    (N : PairLift P.d P'.d)
    (hq : ∀ x, atGeom N.a.hom (onPoints P.q x) = onPoints P'.q (atGeom M.a.hom x))
    (hv : ∀ x, atGeom N.b.hom (onPoints R.v x) = onPoints S.v (atGeom M.b.hom x))
    (hZ : ∀ σ x, atGeom (N.Z σ) (onPoints R.v x) = onPoints P'.q (atGeom (M.Z σ) x)) :
    P.Comparison P' where
  ambient := M.transport R.maxTsc.1 R.maxT.1 S.maxTsc.1 S.maxT.1
  target := N.transport P.torusQ R.torusV P'.torusQ S.torusV
  bijTsc := classes_bijective M.a (onClasses M.a.hom) (fun _ => rfl)
  bijT := classes_bijective M.b (onClasses M.b.hom) (fun _ => rfl)
  bijQ := classes_bijective N.a (onClasses N.a.hom) (fun _ => rfl)
  bijV := classes_bijective N.b (onClasses N.b.hom) (fun _ => rfl)
  first x := (classes_square R.maxTsc.1 P'.torusQ M.a.hom N.a.hom hq x).symm
  second y := (classes_square R.maxT.1 S.torusV M.b.hom N.b.hom hv y).symm
  correction σ y := by
    change classMap P'.q (onClasses (M.Z σ) (classAction R.T σ y)) =
      onClasses (N.Z σ) (classAction R.V σ (classMap R.v y))
    rw [← classMap_action, classes_square R.maxT.1 P'.torusQ _ _ (hZ σ)]

end PairLift
end Langlands.Stabilization.TwistedElliptic.TorusResolution

import Langlands.Stabilization.TwistedElliptic.AlignedResolution
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.LeftExtension

/-! # Restriction to an elliptic torus: reduction to its inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

namespace Adelic

variable {S U : CommGroupScheme (Spec (CommRingCat.of F))}

theorem classMap_extend (f : S.toGrp ⟶ U.toGrp) (x : Adelic.Points S 𝔸[F]) :
    classMap f (proj S (extend S.toGrp x)) =
      proj U (extend U.toGrp (affinePointsTarget _ f _ x)) := by
  change proj U ((_ ≫ x) ≫ f.hom.hom) = proj U (_ ≫ x ≫ f.hom.hom)
  rw [Category.assoc]

theorem map_square {S' T' U' V' : CommGroupScheme (Spec (CommRingCat.of F))}
    {f : S'.toGrp ⟶ T'.toGrp} {g : T'.toGrp ⟶ V'.toGrp}
    {f' : S'.toGrp ⟶ U'.toGrp} {g' : U'.toGrp ⟶ V'.toGrp} (h : f ≫ g = f' ≫ g')
    (x : Adelic.Points S' (GeomAdeles F)) : map g (map f x) = map g' (map f' x) := by
  change (x ≫ f.hom.hom) ≫ g.hom.hom = (x ≫ f'.hom.hom) ≫ g'.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]

theorem classMap_proj_map {S' T' U' V' : CommGroupScheme (Spec (CommRingCat.of F))}
    {f : S'.toGrp ⟶ T'.toGrp} {g : T'.toGrp ⟶ V'.toGrp}
    {f' : S'.toGrp ⟶ U'.toGrp} {g' : U'.toGrp ⟶ V'.toGrp} (h : f ≫ g = f' ≫ g')
    (x : Adelic.Points S' (GeomAdeles F)) :
    classMap g (proj T' (map f x)) = proj V' (map g' (map f' x)) :=
  congrArg (proj V') (map_square h x)

variable {A B C : GroupScheme (Spec (CommRingCat.of F))}

theorem wideMap_comp_apply (f : A ⟶ B) (g : B ⟶ C) (x : WidePoints A) :
    wideMap g (wideMap f x) = wideMap (f ≫ g) x := by
  change (x ≫ f.hom.hom) ≫ g.hom.hom = x ≫ (f ≫ g).hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

omit [NumberField F] in
theorem onPoints_comp_apply (f : A ⟶ B) (g : B ⟶ C) (x : Geom A) :
    GaloisH1.onPoints g (GaloisH1.onPoints f x) = GaloisH1.onPoints (f ≫ g) x := by
  change (x ≫ f.hom.hom) ≫ g.hom.hom = x ≫ (f ≫ g).hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

theorem diagonal_onPoints (f : A ⟶ B) (x : Geom A) :
    diagonal B (GaloisH1.onPoints f x) = wideMap f (diagonal A x) := by
  change _ ≫ x ≫ f.hom.hom = (_ ≫ x) ≫ f.hom.hom
  rw [Category.assoc]

theorem wideMap_action (f : A ⟶ B) (σ : Gal F) (x : WidePoints A) :
    wideMap f (action A σ x) = action B σ (wideMap f x) := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

/-- Postcomposition with a homomorphism of covers preserves lifted conjugation. -/
theorem liftedConjugation_map {H : GroupScheme (Spec (CommRingCat.of F))} (c : A ⟶ B)
    {π : A ⟶ H} {π' : B ⟶ H} (hπ : c ≫ π' = π) {Z : SubgroupFunctor H} {h : WidePoints H}
    {x y : WidePoints A} (hl : LiftedConjugation π Z h x y) :
    LiftedConjugation π' Z h (wideMap c x) (wideMap c y) := by
  obtain ⟨U, p, k, h1, h2, h3, hz, hy⟩ := hl
  refine ⟨U, p, k ≫ c.hom.hom, h1, h2, h3, ?_, ?_⟩
  · rw [Category.assoc, ← Grp.comp_hom_hom, hπ]
    exact hz
  · change p ≫ y ≫ c.hom.hom = (k ≫ c.hom.hom) * (p ≫ x ≫ c.hom.hom) * (k ≫ c.hom.hom)⁻¹
    rw [← Category.assoc, hy, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]

end Adelic

/-- A square of isomorphisms read backwards. -/
theorem iso_inv_square' {C : Type*} [Category C] {P Q P' Q' : C} {f : P ⟶ Q} {g : P' ⟶ Q'}
    (b : P ≅ P') (c : Q ≅ Q') (h : f ≫ c.hom = b.hom ≫ g) : g ≫ c.inv = b.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, c.hom_inv_id, Category.comp_id]

namespace TorusResolution

variable {I₁ I₂ : GroupScheme (Spec (CommRingCat.of F))} [Smooth I₁.X.hom] [IsAffineHom I₁.X.hom]
  [Smooth I₂.X.hom] [IsAffineHom I₂.X.hom] {i₁ : I₁ ⟶ L.group} {i₂ : I₂ ⟶ L.group}

/-- The ambient cochain condition of `SpecialBracket`, for a torus resolution
of an arbitrary subgroup of `G*`. -/
def InnerAb (R : TorusResolution i₁) (D : TwistedInnerForm θ L)
    (g : AdelicGroupPoints F G) (z : R.AmbientH0) : Prop :=
  ∃ (X : WidePoints R.CG) (t : WidePoints R.T.toGrp)
    (w : Gal F → WidePoints R.Tsc.toGrp) (U : Gal F → Geom R.CG),
    D.linearPart g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t ∧
    IsLocallyConstant U ∧
    (∀ σ : Gal F, IsCentralPoint
      (D.u σ * (GaloisH1.onPoints (R.πG ≫ R.dG) (U σ))⁻¹)) ∧
    (∀ σ : Gal F, ∃ y : WidePoints R.CG,
      LiftedConjugation (R.πG ≫ R.dG) (center L.group) (wideMap R.t t)
        (diagonal R.CG (U σ)) y ∧
      X * y = diagonal R.CG (U σ) * action R.CG σ X * wideMap R.tsc (w σ)) ∧
    ∃ h : (1, w, t) ∈ R.ambient.cycles, R.ambient.classOf ⟨(1, w, t), h⟩ = z

theorem innerAb_iff_hasInnerAb {q : Geom L.group} {M : StableModel L q} (R : TorusResolution M.i)
    (D : TwistedInnerForm θ L) (g : AdelicGroupPoints F G) (z : R.AmbientH0) :
    R.InnerAb D g z ↔ R.HasInnerAb D g z := Iff.rfl

/-- The map of ambient complexes `[Tsc → T]` given by maps of the two tori. -/
def ambientMap (R₁ : TorusResolution i₁) (R₂ : TorusResolution i₂)
    (sc : R₁.Tsc.toGrp ⟶ R₂.Tsc.toGrp) (torus : R₁.T.toGrp ⟶ R₂.T.toGrp)
    (h : R₁.r ≫ torus = sc ≫ R₂.r) : R₁.ambient.Map R₂.ambient where
  a := 1
  b := Adelic.map sc
  c := Adelic.map torus
  actA _ _ := rfl
  actB := map_action sc
  actC := map_action torus
  squareF _ := map_one _
  squareG x := map_square h x

/-- Transport of the ambient cochain condition along maps of the covers and tori. -/
theorem InnerAb.map {R₁ : TorusResolution i₁} {R₂ : TorusResolution i₂}
    {D : TwistedInnerForm θ L}
    (cover : R₁.CG ⟶ R₂.CG) (hc : cover ≫ R₂.πG ≫ R₂.dG = R₁.πG ≫ R₁.dG)
    (torus : R₁.T.toGrp ⟶ R₂.T.toGrp) (ht : torus ≫ R₂.t = R₁.t)
    (sc : R₁.Tsc.toGrp ⟶ R₂.Tsc.toGrp) (hs : sc ≫ R₂.tsc = R₁.tsc ≫ cover)
    (hr : R₁.r ≫ torus = sc ≫ R₂.r) {g : AdelicGroupPoints F G} {z : R₁.AmbientH0}
    (h : R₁.InnerAb D g z) : R₂.InnerAb D g ((ambientMap R₁ R₂ sc torus hr).onH0 z) := by
  obtain ⟨X, t, w, U, hX, hU, hZ, hy, hcyc, rfl⟩ := h
  refine ⟨wideMap cover X, wideMap torus t, fun σ => wideMap sc (w σ),
    fun σ => GaloisH1.onPoints cover (U σ), ?_, hU.comp _, ?_, ?_, ?_⟩
  · rw [hX, wideMap_comp_apply, wideMap_comp_apply, hc, ht]
  · intro σ
    rw [onPoints_comp_apply, hc]
    exact hZ σ
  · intro σ
    obtain ⟨y, hl, he⟩ := hy σ
    refine ⟨wideMap cover y, ?_, ?_⟩
    · rw [wideMap_comp_apply, ht, diagonal_onPoints]
      exact liftedConjugation_map cover hc hl
    · have he' := congrArg (wideMap cover) he
      rw [map_mul, map_mul, map_mul] at he'
      rw [he', diagonal_onPoints, ← wideMap_action, wideMap_comp_apply R₁.tsc cover, ← hs,
        ← wideMap_comp_apply]
  · let φ := ambientMap R₁ R₂ sc torus hr
    have he : (φ.cycles ⟨(1, w, t), hcyc⟩).val =
        (1, fun σ => wideMap sc (w σ), wideMap torus t) :=
      Prod.ext (funext fun _ => rfl) rfl
    exact ⟨he ▸ (φ.cycles ⟨(1, w, t), hcyc⟩).property,
      congrArg R₂.ambient.classOf (Subtype.ext he.symm)⟩

end TorusResolution

namespace EndoscopicTorus

namespace Alignment

set_option maxHeartbeats 1800000

variable {T : EndoscopicTorus L} {X : SpecialData D} (a : T.Alignment X)

theorem toSpecial_classEdge (x : Adelic.Points T.R.V 𝔸[F]) :
    a.toSpecial (T.R.tori.classEdge x) =
      X.R.tori.classEdge (affinePointsTarget _ a.quotient.hom _ x) := by
  apply congrArg X.R.tori.classes.classOf
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    exact (map_one _).trans (map_one _).symm
  · funext σ
    exact (congrArg (classMap a.sc.hom) (map_one _)).trans ((map_one _).trans (map_one _).symm)
  · exact classMap_extend a.quotient.hom x

theorem continuous_toSpecial : Continuous a.toSpecial := by
  let t : GroupTopology T.R.ClassH0 := ⟨TopologicalSpace.induced a.toSpecial inferInstance,
    isTopologicalGroup_induced a.toSpecial⟩
  apply continuous_iff_le_induced.mpr
  change T.R.tori.classTopology.toTopologicalSpace ≤ t.toTopologicalSpace
  apply GroupTopology.toTopologicalSpace_le.mpr
  apply sInf_le
  apply continuous_iff_coinduced_le.mp
  apply continuous_induced_rng.mpr
  have h : a.toSpecial ∘ T.R.tori.classEdge =
      X.R.tori.classEdge ∘ affinePointsTarget _ a.quotient.hom _ :=
    funext a.toSpecial_classEdge
  rw [h]
  exact (GroupTopology.coinduced_continuous _).comp (continuous_affinePointsTarget _ _ _)

/-- Surjectivity of `H⁰ab(𝔸_F/F, T^θ \\ G) → H⁰ab(𝔸_F/F, I_q \\ G)` when the
adelic classes of `S_sc` have vanishing `H²`. -/
theorem surjective_toSpecial (hd : AdelicCoefficientStatement.{u})
    (h : CoeffComplex.VanishesTwo (Gal F) (Classes X.R.Ssc)) :
    Function.Surjective a.toSpecial := by
  intro y
  induction y using QuotientGroup.induction_on with
  | _ z =>
    obtain ⟨u,hu⟩ := h z.val.1 z.property.1 z.property.2.2.1
    let w := X.R.tori.classes.toCycles ((hd (F := F)).1 X.R.tori).2 (u,1)
    let c := z / w
    have h1 (p : Gal F × Gal F) : c.val.1 p = 1 := div_eq_one.mpr (hu p.1 p.2).symm
    let c1 : Gal F × Gal F → Classes X.R.Ssc := c.val.1
    let c2 : Gal F → Classes X.R.Tsc := c.val.2.1
    let c3 : Classes X.R.V := c.val.2.2
    let t : Gal F → Classes T.R.Tsc := fun σ => classMap a.sc.inv (c2 σ)
    let v : Classes T.R.V := classMap a.quotient.inv c3
    have hb (σ τ : Gal F) :
        classAction T.R.Tsc σ (t τ) * t σ = classMap T.R.f 1 * t (σ * τ) := by
      have he : classAction X.R.Tsc σ (c2 τ) * c2 σ =
          classMap X.R.f (c1 (σ,τ)) * c2 (σ * τ) := c.property.2.2.2.1 σ τ
      rw [show c1 (σ,τ) = 1 from h1 (σ,τ), map_one, one_mul] at he
      rw [map_one, one_mul, ← classMap_action, ← map_mul, he]
    have hv (σ : Gal F) :
        classAction T.R.V σ v = classMap (T.R.r ≫ T.R.v) (t σ) * v := by
      have he : classAction X.R.V σ c3 =
          classMap (X.R.r ≫ X.R.v) (c2 σ) * c3 := c.property.2.2.2.2 σ
      rw [← classMap_action, he, map_mul,
        classMap_square (iso_inv_square' a.sc a.quotient a.commutes)]
    let b : T.R.tori.classes.cycles := ⟨(1, t, v), by
      refine ⟨IsLocallyConstant.one, c.property.2.1.comp _, ?_, hb, hv⟩
      intros
      simp⟩
    have he : a.inclusion.cycles b = c := by
      apply Subtype.ext
      refine Prod.ext (funext fun p => (h1 p).symm) (Prod.ext (funext fun σ => ?_) ?_)
      · exact classMap_inverse a.sc.symm (c2 σ)
      · exact classMap_inverse a.quotient.symm c3
    have hw : X.R.tori.classes.classOf w = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨(u,1),rfl⟩
    refine ⟨T.R.tori.classes.classOf b, ?_⟩
    change X.R.tori.classes.classOf (a.inclusion.cycles b) = X.R.tori.classes.classOf z
    rw [he, show c = z / w from rfl, map_div, hw, div_one]

theorem toSpecial_ambientToClasses (z : T.R.AmbientH0) :
    a.toSpecial (T.R.ambientToClasses z) = X.R.ambientToClasses
      ((TorusResolution.ambientMap T.R X.R a.sc.hom a.torus.hom a.square).onH0 z) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    apply congrArg X.R.tori.classes.classOf
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext p
      exact (map_one (proj X.R.Ssc)).symm
    · rfl
    · exact classMap_proj_map a.overQuotient y.val.2.2

/-- The compatibility of the two ambient edges, from the inner-form abelianization. -/
theorem compatible (hG : IsConnectedReductive G) (hb : SpecialBracketStatement.{u}) :
    a.Compatible := by
  obtain ⟨b, hb⟩ := (hb hG D X.R X.special).1
  refine ⟨fun g => ?_, fun g z t hz ht => ?_⟩
  · have hx : X.R.InnerAb D g (b g) := (hb g (b g)).mpr rfl
    exact ⟨_, TorusResolution.InnerAb.map a.cover.inv
      (by rw [← a.overGroup, Iso.inv_hom_id_assoc]) a.torus.inv
      (by rw [← a.overTorus, Iso.inv_hom_id_assoc]) a.sc.inv
      (iso_inv_square' a.sc a.cover a.overSc.symm).symm (iso_inv_square' a.sc a.torus a.square) hx⟩
  · have h1 := (hb g t).mp ht
    have h2 := (hb g _).mp (TorusResolution.InnerAb.map (R₁ := T.R) a.cover.hom a.overGroup
      a.torus.hom a.overTorus a.sc.hom a.overSc a.square hz)
    rw [a.toSpecial_ambientToClasses, ← h2, h1]

section Lift

open Endoscopy.LocalDuality GeometricRoot Multiplicative

/-- The image of `H¹(𝔸_F/F, Ssc)` through `Usc` dies in the complex for the special point.
Its middle cocycle is the boundary of the cocycle in degree `-2`. -/
theorem toSpecial_fromFixed {g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp}
    (hg : g ≫ T.j = X.R.f ≫ a.sc.inv) (c : First X.R.Ssc) :
    a.toSpecial (T.fromFixed (mapContinuousH1Hom (classMap g) (classMap_action g) c)) = 1 := by
  obtain ⟨z,hz,e⟩ := c.property
  rw [← (Subtype.ext e : lcClass z hz = c)]
  change a.toSpecial (T.R.tori.classes.fromH1 (classMap T.j) (classMap_action T.j)
    T.classMap_zero (lcClass (mapCocycle (classMap g) (classMap_action g) z) (hz.comp _))) = 1
  rw [CoeffComplex.fromH1_lcClass]
  apply (QuotientGroup.eq_one_iff _).mpr
  change ∃ y, X.R.tori.classes.boundary y =
    a.inclusion.triples (T.R.tori.classes.middleCycle (classMap T.j) (classMap_action T.j)
      T.classMap_zero (mapCocycle (classMap g) (classMap_action g) z) (hz.comp _)).val
  refine ⟨(⟨z.val, hz⟩, 1), ?_⟩
  refine Prod.ext (funext fun ⟨σ,τ⟩ => ?_) (Prod.ext (funext fun σ => ?_) ?_)
  · change (σ • z.val τ) * z.val σ / z.val (σ * τ) = 1
    rw [z.property, mul_comm, div_self']
  · change classMap X.R.f (z.val σ) * classAction X.R.Tsc σ 1 / 1 =
      classMap a.sc.hom (classMap T.j (classMap g (z.val σ)))
    rw [map_one, mul_one, div_one, classMap_comp, classMap_comp, ← Category.assoc, hg,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change classMap (X.R.r ≫ X.R.v) 1 = classMap a.quotient.hom 1
    rw [map_one, map_one]

/-- The factorization through the pre-endoscopic torus, from Tate–Nakayama and
the lattice containment of Labesse II.4.4. -/
theorem lift_of_factor (hc : GeometricCharacterStatement.{u}) (hp : PreCharacterStatement.{u})
    (A : EllipticEndoscopy L) {X : SpecialData D} (a : A.E.torus.Alignment X) {χ : X.R.K}
    (hχ : a.Restricts χ A.E.character) (hS : IsAnisotropic X.R.Ssc.toGrp)
    {g : X.R.Ssc.toGrp ⟶ A.E.torus.Usc.toGrp} (hg : g ≫ A.E.torus.j = X.R.f ≫ a.sc.inv)
    (hf : ∀ (κ : A.E.torus.DualPoint) (P : A.E.torus.PreTorus κ),
      (∀ ν : Adelic.X X.R.Ssc, κ.val (ofAdd (ν ≫ geomTorusMap g)) = 1) →
      ∃ j : X.R.Ssc.toGrp ⟶ P.A.toGrp, j ≫ P.i = g) :
    Nonempty (a.Lift A.D.torus) := by
  have hk (ν : Adelic.X X.R.Ssc) : A.D.κ.val (ofAdd (ν ≫ geomTorusMap g)) = 1 := by
    obtain ⟨e, he, _⟩ := (hc X.R.Ssc X.R.maxSsc.1 hS).2
    have hν := (he ν _).mp rfl
    have ht := (hp X.R.Ssc X.R.maxSsc.1 hS).2 A.E.torus.Usc g A.E.torus.torusUsc
      A.D.elliptic ν _ hν
    rw [A.D.induces _ _ ht, ← hχ, a.toSpecial_fromFixed hg, map_one, map_one]
  obtain ⟨j, hj⟩ := hf A.D.κ A.D.torus hk
  exact ⟨⟨j, by rw [← Category.assoc, hj, hg]⟩⟩

end Lift

end Alignment

end EndoscopicTorus

/-- The two arrows of Labesse IV.3 for an elliptic special point, from the
aligned resolution, the anisotropic torus `S_sc`, the lattice containment of II.4.4,
Tate–Nakayama, the inner-form abelianization, the connected enlargement and the
normalized measure. -/
theorem endoscopicRestriction_of_inputs (hp : PreCharacterStatement.{u})
    (hc : GeometricCharacterStatement.{u}) (hb : SpecialBracketStatement.{u})
    (he : ConnectedEnlargementStatement.{u}) (hm : SpecialMeasureStatement.{u})
    (h1 : AlignedResolutionStatement.{u}) (h2 : SpecialTorusStatement.{u})
    (h3 : PreFactorStatement.{u}) : EndoscopicRestrictionStatement.{u} := by
  intro F _ _ L G hG θ D X hX
  refine ⟨fun T hT hq => ⟨?_, fun a => ?_⟩, fun A a χ hχ => ?_⟩
  · obtain ⟨M, R, ⟨e⟩⟩ := h1 hG D T hT X.point X.special hq
    obtain ⟨P⟩ := ((he D X.point X.special).2 M).2 R
    obtain ⟨dx, hdx, _⟩ := (hm hG D P X.special).1
    exact ⟨⟨X.point, X.special, M, R, P, dx, hdx⟩, rfl,
      ⟨⟨hq, e.cover, e.overGroup, e.torus, e.overTorus, e.sc, e.overSc, e.square,
        e.quotient, e.overQuotient⟩⟩⟩
  · obtain ⟨hS, -⟩ := h2 hG D X hX T hT a
    exact ⟨a.continuous_toSpecial, a.surjective_toSpecial adelicCoefficient.{u}
      (hp X.R.Ssc X.R.maxSsc.1 hS).1, a.compatible hG hb⟩
  · obtain ⟨hS, g, hg⟩ := h2 hG D X hX A.E.torus A.D.elliptic a
    exact EndoscopicTorus.Alignment.lift_of_factor hc hp A a hχ hS hg
      (h3 hG D X hX A.E.torus A.D.elliptic a g hg)

end Langlands.Stabilization.TwistedElliptic

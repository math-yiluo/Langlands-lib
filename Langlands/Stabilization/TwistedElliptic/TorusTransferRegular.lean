import Langlands.Stabilization.TwistedElliptic.QuasiSplitTorusTransfer
import Langlands.Stabilization.Elliptic.TwistedTorusTransferAlgebra
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.CentralIsogeny.QuasiSplitLift
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Rational.QuasiSplitSteinbergQuotient
import Langlands.GroupScheme.Torus.RationalDensity
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.ConjugacyTransporter
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Langlands.GroupScheme.Rational.TorusDerivedCentralRank
import Langlands.AbelianScheme.AlgClosedIsogenyPoints
import Langlands.GroupScheme.Rational.NormalSubgroupIntersectionProof
import Langlands.GroupScheme.Derived.MaximalTorusIntersectionReduction
import Langlands.GroupScheme.Derived.ConnectedSmoothness
import Langlands.GroupScheme.Derived.ConnectednessProof
import Langlands.GroupScheme.AffinePoints
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.RelativeRoots
import Langlands.GroupScheme.Rational.PureInnerTwistTorusReduction
import Langlands.GroupScheme.Rational.GeometricPointHom
import Langlands.GroupScheme.Torus.CocharacterSublattice

/-! # Strongly regular points and rational conjugacy for maximal torus transfer

The regular-point, central decomposition and rationality arguments adapt
`Stabilization.Elliptic.TwistedTorusRegularPoint`, `TwistedTorusDerived`
and `SimplyConnectedClassRationalProof` to arbitrary universes. Here the
centralizing torus in the rationality argument may be purely geometric.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusTransfer

open GroupScheme Endoscopy Langlands.AlgebraicGeometry.PointTopology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Let `d : D ⟶ G` be the derived subgroup of a connected reductive group over `F` and `K` an
algebraically closed field over `F`. There are a closed central subgroup `z : Z ⟶ G` (the
maximal central torus) and an integer `m > 0` such that every point of `G` with values in `K`
is `z(ζ) d(e)`, and `ζ ^ m = 1` whenever `z(ζ)` lies in the image of `d`. -/
theorem exists_centralTorus_decomposition {F : Type u} [Field F] (K : Type u) [Field K]
    [IsAlgClosed K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {D : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} (hd : IsDerivedSubgroup d) :
    ∃ (Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G) (m : ℕ), 0 < m ∧
      IsCentral z ∧ IsClosedSubgroup z ∧
      (∀ g : G.affinePoints (CommAlgCat.of F K), ∃ (ζ : Z.affinePoints (CommAlgCat.of F K))
        (e : D.affinePoints (CommAlgCat.of F K)),
          g = Z.affinePointsTarget z _ ζ * D.affinePointsTarget d _ e) ∧
      ∀ (ζ : Z.affinePoints (CommAlgCat.of F K)) (e : D.affinePoints (CommAlgCat.of F K)),
        Z.affinePointsTarget z _ ζ = D.affinePointsTarget d _ e → ζ ^ m = 1 := by
  obtain ⟨Z, z, hz, hiso⟩ := hd.exists_maximalCentralRelativeTorus_product hG
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F) :=
    Spec.map (CommRingCat.ofHom (algebraMap F K))
  let φ := prodHom z d (hz.2.1.commute_values d)
  have hsurj := hiso.isIsogeny.pointsHom_surjective s
  have hfin : Finite (pointsHom φ (Over.mk s)).ker := hiso.isIsogeny.finite_ker_pointsHom s
  refine ⟨Z, z, Nat.card (pointsHom φ (Over.mk s)).ker, Nat.card_pos, hz.2.1, hz.1, ?_, ?_⟩
  · intro g
    obtain ⟨p, hp⟩ := hsurj g
    refine ⟨(productPointsEquiv Z D (Over.mk s) p).1, (productPointsEquiv Z D (Over.mk s) p).2, ?_⟩
    rw [affinePointsTarget_apply, affinePointsTarget_apply, ← hp]
    exact comp_prodHom z d (hz.2.1.commute_values d) (Over.mk s) p
  · intro ζ e he
    rw [affinePointsTarget_apply, affinePointsTarget_apply] at he
    let p := (productPointsEquiv Z D (Over.mk s)).symm (ζ, e⁻¹)
    have hp : p ∈ (pointsHom φ (Over.mk s)).ker := by
      rw [MonoidHom.mem_ker]
      change p ≫ φ.hom.hom = 1
      rw [comp_prodHom]
      simp only [p, MulEquiv.apply_symm_apply]
      rw [he]
      change pointsHom d (Over.mk s) e * pointsHom d (Over.mk s) e⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    have h1 : (⟨p, hp⟩ : (pointsHom φ (Over.mk s)).ker) ^
        Nat.card (pointsHom φ (Over.mk s)).ker = 1 := pow_card_eq_one'
    have h2 : p ^ Nat.card (pointsHom φ (Over.mk s)).ker = 1 := congrArg Subtype.val h1
    have h3 := congrArg (fun q => (productPointsEquiv Z D (Over.mk s) q).1) h2
    simp only [map_pow, map_one, p, MulEquiv.apply_symm_apply, Prod.pow_fst, Prod.fst_one] at h3
    exact h3

/-- The derived subgroup of a quasi-split group is quasi-split: it is connected reductive,
and a field-defined geometric Borel subgroup of `G` meets it in one of `D`. -/
theorem isQuasiSplit_derived {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsQuasiSplit G)
    {D : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} (hd : IsDerivedSubgroup d) :
    IsQuasiSplit D := by
  have hGr := hG.isConnectedReductive
  let : Smooth G.X.hom := hGr.smooth
  let : IsAffineHom G.X.hom := hGr.isAffineHom
  let : ConnectedSpace G.X.left := hGr.connectedSpace
  have hDs : Smooth D.X.hom := hd.smooth_of_connected inferInstance inferInstance inferInstance
  have hDc : ConnectedSpace D.X.left := derivedSubgroupConnectedness F G D d hd inferInstance
  obtain ⟨B, i, hi⟩ := hG.exists_isGeometricBorelSubgroup
  obtain ⟨C, c, hc, -⟩ := ((normalSubgroupIntersection F G inferInstance inferInstance
    inferInstance).2 D d hd.1 hDs hDc hd.isNormal).2 B i hi
  exact ⟨hd.isConnectedReductive hGr, C, c, hc⟩

/-- Multiplication by a positive integer on a torus over the algebraic closure of a field of
characteristic zero is surjective on the underlying space. -/
theorem surjective_multiplication {F : Type u} [Field F] [CharZero F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) (m : ℕ)
    (hm : 0 < m) :
    Function.Surjective (multiplication ((CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj T).toGrp (m : ℤ)).hom.hom.left := by
  have hS := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) T hT
  let R := hS.realizeCocharacterSublattice ⊤ m hm (fun _ => Submodule.mem_top)
  rw [← R.reverse_hom]
  have : Surjective (CommGroupScheme.groupHom R.reverse).hom.hom.left :=
    R.reverse_isIsogeny.2.2
  have : Surjective (CommGroupScheme.groupHom R.hom).hom.hom.left := R.hom_isIsogeny.2.2
  have : Surjective ((CommGroupScheme.groupHom R.reverse ≫
      CommGroupScheme.groupHom R.hom).hom.hom.left) := by
    change Surjective ((CommGroupScheme.groupHom R.reverse).hom.hom.left ≫
      (CommGroupScheme.groupHom R.hom).hom.hom.left)
    infer_instance
  exact Scheme.Hom.surjective _

/-- Let `j : A → G` be a maximal torus of a connected reductive group over a field of
characteristic zero, `T` a torus and `f : T → A` an isomorphism over the algebraic closure.
For every positive integer `m` some rational point `t` of `T` has the property that the
`m`-th power of `j(f(t))` is strongly regular: its all-test centralizer lies in `A`. -/
theorem exists_rationalPoint_pow_stronglyRegular {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {j : A.toGrp ⟶ G} (hj : IsMaximalTorus j)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj A)
    (m : ℕ) (hm : 0 < m) :
    ∃ t : rationalPoints T.toGrp,
      ∀ {Z : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
        (c : Z ⟶ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).X),
        c * (toUnit Z ≫ (rationalPoints.map
            ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j)
            (rationalPoints.map (CommGroupScheme.groupHom f.hom)
              (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) T.toGrp t))) ^ m) =
          (toUnit Z ≫ (rationalPoints.map
            ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j)
            (rationalPoints.map (CommGroupScheme.groupHom f.hom)
              (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) T.toGrp t))) ^ m) *
            c →
        ∃ s : Z ⟶ ((CommGroupScheme.baseChange
            (algebraBaseMap F (AlgebraicClosure F))).obj A).X,
          s ≫ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map j).hom.hom =
            c := by
  let K := AlgebraicClosure F
  let b := algebraBaseMap F K
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  have hjK := (maximalTorusBaseChange F K G A j hj.1 hj.2.1).mp hj
  obtain ⟨U, hU, hUne, hUreg⟩ :=
    algClosedStronglyRegularTorusPoint K _ hG.baseChange_toAlgebraicClosure _ _ hjK
  -- the open set of points whose `m`-th power has image in `U`
  let mu := (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp (m : ℤ)).hom.hom.left
  let φ := (CommGroupScheme.groupHom f.hom).hom.hom.left
  let W : Set ((CommGroupScheme.baseChange b).obj T).X.left := (mu ≫ φ) ⁻¹' U
  have hW : IsOpen W := hU.preimage (mu ≫ φ).continuous
  have hWne : W.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    have hinv : CommGroupScheme.groupHom f.inv ≫ CommGroupScheme.groupHom f.hom = 𝟙 _ := by
      change CommGroupScheme.groupHom (f.inv ≫ f.hom) = _
      rw [f.inv_hom_id]
      rfl
    obtain ⟨x, hx⟩ := surjective_multiplication T hT m hm
      ((CommGroupScheme.groupHom f.inv).hom.hom.left u)
    refine ⟨x, ?_⟩
    change (φ (mu x)) ∈ U
    have hx' : mu x = (CommGroupScheme.groupHom f.inv).hom.hom.left u := hx
    rw [hx']
    have h2 := congrArg (fun ψ => ψ.hom.hom.left u) hinv
    simp only [Grp.comp_hom_hom, Over.comp_left] at h2
    change ((CommGroupScheme.groupHom f.inv).hom.hom.left ≫ φ) u = _ at h2
    rw [Scheme.Hom.comp_apply] at h2
    rw [h2]
    exact hu
  have hdense : HasDenseRationalPoints F T.X :=
    IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting torusFiniteGaloisSplitting hT
  obtain ⟨y, hyW, hy⟩ :=
    (dense_geometricRationalPointHom (K := K) T.toGrp hdense).inter_open_nonempty W hW hWne
  simp only [Set.mem_iUnion, Set.mem_range] at hy
  obtain ⟨p, a, rfl⟩ := hy
  refine ⟨p, ?_⟩
  intro Z c hc
  let tK : rationalPoints ((CommGroupScheme.baseChange b).obj T).toGrp :=
    baseChangeSectionHom b T.toGrp p
  let v : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ ((CommGroupScheme.baseChange b).obj A).X :=
    tK ≫ (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp (m : ℤ)).hom.hom ≫
      (CommGroupScheme.groupHom f.hom).hom.hom
  have hv : Set.range v.left ⊆ U := by
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    rintro _ ⟨a', rfl⟩
    rw [Subsingleton.elim (α := Spec (CommRingCat.of K)) a' a]
    exact hyW
  apply hUreg v hv c
  have hvj : v ≫ ((GroupScheme.baseChange b).map j).hom.hom =
      (rationalPoints.map ((GroupScheme.baseChange b).map j)
        (rationalPoints.map (CommGroupScheme.groupHom f.hom) tK)) ^ m := by
    have h1 : tK ≫ (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp
        (m : ℤ)).hom.hom = tK ^ m := by
      rw [points_multiplication, zpow_natCast]
    change (tK ≫ (multiplication ((CommGroupScheme.baseChange b).obj T).toGrp
        (m : ℤ)).hom.hom ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫ _ = _
    rw [← Category.assoc tK, h1]
    change rationalPoints.map ((GroupScheme.baseChange b).map j)
      (rationalPoints.map (CommGroupScheme.groupHom f.hom) (tK ^ m)) = _
    rw [map_pow, map_pow]
  rw [hvj]
  exact hc

/-- A point over a Galois extension, possibly infinite, of a scheme over `k`, fixed by every
automorphism of the extension, comes from a rational point. -/
theorem exists_rationalPoint_of_fixed {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (X : Over (Spec (CommRingCat.of k))) (z : Spec (CommRingCat.of K) ⟶ X.left)
    (hz : z ≫ X.hom = TorusDensity.specBase k K)
    (hfix : ∀ σ : K ≃ₐ[k] K, TorusDensity.specGal σ ≫ z = z) :
    ∃ p : Langlands.AlgebraicGeometry.PointTopology.RationalPoint k X,
      TorusDensity.specBase k K ≫ p.left = z := by
  obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨R, f, hf, y0, hy0⟩ := Scheme.exists_Spec_apply_eq (z pt)
  have hsub : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hrange : Set.range z ⊆ Set.range f := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q pt]
    exact ⟨y0, hy0⟩
  set l := IsOpenImmersion.lift f z hrange with hl_def
  have hl : l ≫ f = z := IsOpenImmersion.lift_fac _ _ _
  set ψ := Spec.preimage l with hψ_def
  have hψl : Spec.map ψ = l := Spec.map_preimage l
  have hfixψ : ∀ a, ψ.hom a ∈ Set.range (algebraMap k K) := by
    intro a
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have h1 : TorusDensity.specGal σ ≫ l = l := by
      rw [← cancel_mono f, Category.assoc, hl, hfix]
    have h2 : ψ ≫ CommRingCat.ofHom (σ : K →+* K) = ψ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψl]
      exact h1
    exact congrArg (fun g => g.hom a) h2
  have hleft : Function.LeftInverse (Function.invFun (algebraMap k K)) (algebraMap k K) :=
    Function.leftInverse_invFun (algebraMap k K).injective
  let ψ₀ : R →+* k := (RingEquiv.ofLeftInverse hleft).symm.toRingHom.comp
    (ψ.hom.codRestrict (algebraMap k K).range fun a => hfixψ a)
  have hψ₀ : CommRingCat.ofHom ψ₀ ≫ CommRingCat.ofHom (algebraMap k K) = ψ := by
    ext a
    change algebraMap k K ((RingEquiv.ofLeftInverse hleft).symm
      (ψ.hom.codRestrict (algebraMap k K).range (fun a => hfixψ a) a)) = ψ.hom a
    rw [← RingEquiv.ofLeftInverse_apply hleft, RingEquiv.apply_symm_apply]
    rfl
  let p₀ : Spec (CommRingCat.of k) ⟶ X.left := Spec.map (CommRingCat.ofHom ψ₀) ≫ f
  have hp₀ : TorusDensity.specBase k K ≫ p₀ = z := by
    rw [← Category.assoc, ← Spec.map_comp, hψ₀, hψl, hl]
  have hover : p₀ ≫ X.hom = 𝟙 _ := by
    set g := p₀ ≫ X.hom
    have hg : TorusDensity.specBase k K ≫ g = TorusDensity.specBase k K := by
      rw [← Category.assoc, hp₀, hz]
    rw [← Spec.map_preimage g] at hg ⊢
    rw [← Spec.map_comp] at hg
    have hg' := Spec.map_injective hg
    rw [Spec.map_eq_id]
    ext x
    apply (algebraMap k K).injective
    exact congrArg (fun φ => φ.hom x) hg'
  exact ⟨Over.homMk p₀ (by simpa using hover), hp₀⟩

/-- A nonempty quasi-compact scheme locally of finite type over an algebraically closed
field has a rational point. -/
theorem exists_section_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [Nonempty Y] :
    ∃ σ : Spec (.of K) ⟶ Y, σ ≫ f = 𝟙 _ := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := Y))
  exact ⟨pointOfClosedPoint f y hy, pointOfClosedPoint_comp f y hy⟩

/-- Conjugacy over a field extension of an algebraically closed field `K` gives conjugacy
over `K`: the transporter is a nonempty scheme of finite type over `K`. -/
theorem exists_conj_of_extension {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    [IsAlgClosed K] {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ D.X)
    (w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶ D.X)
    (E : Type u) [Field E] [Algebra F E]
    (q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶ D.X)
    (hg : g * (q ≫ toUnit _ ≫ x) * g⁻¹ = q ≫ w) :
    ∃ g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶ D.X,
      g' * (toUnit _ ≫ x) * g'⁻¹ = w := by
  have hgo : q ≫ w = g ≫ D.conjugationOrbitMap x := by
    rw [comp_conjugationOrbitMap, ← hg, ← Category.assoc, comp_toUnit]
  let s := pullback.lift q g hgo
  let e0 : Spec (CommRingCat.of E) := (⟨⊥, inferInstance⟩ : PrimeSpectrum E)
  have : Nonempty (pullback w (D.conjugationOrbitMap x)).left := ⟨s.left e0⟩
  have hsq := (IsPullback.of_hasPullback w (D.conjugationOrbitMap x)).map (Over.forget _)
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have : LocallyOfFiniteType (D.conjugationOrbitMap x).left := by
    have h := Over.w (D.conjugationOrbitMap x)
    have : LocallyOfFiniteType ((D.conjugationOrbitMap x).left ≫ D.X.hom) := by
      rw [h]; infer_instance
    exact locallyOfFiniteType_of_comp _ D.X.hom
  have : LocallyOfFiniteType (pullback.fst w (D.conjugationOrbitMap x)).left :=
    MorphismProperty.of_isPullback hsq.flip
      (inferInstance : LocallyOfFiniteType (D.conjugationOrbitMap x).left)
  have : QuasiCompact (pullback.fst w (D.conjugationOrbitMap x)).left :=
    MorphismProperty.of_isPullback hsq.flip
      (inferInstance : QuasiCompact (D.conjugationOrbitMap x).left)
  obtain ⟨σ, hσ⟩ := exists_section_of_isAlgClosed (K := K)
    (pullback.fst w (D.conjugationOrbitMap x)).left
  let σ' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶
      pullback w (D.conjugationOrbitMap x) := Over.homMk σ (by
        rw [← Over.w (pullback.fst w (D.conjugationOrbitMap x)), ← Category.assoc, hσ]
        exact Category.id_comp _)
  have hσ' : σ' ≫ pullback.fst w (D.conjugationOrbitMap x) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact hσ
  refine ⟨σ' ≫ pullback.snd w (D.conjugationOrbitMap x), ?_⟩
  rw [← comp_conjugationOrbitMap, Category.assoc, ← pullback.condition, ← Category.assoc, hσ',
    Category.id_comp]

variable {F : Type u} [Field F] {D : GroupScheme (Spec (CommRingCat.of F))}

/-- Steinberg rationality when the centralizer lies in a geometric torus. -/
theorem fixed_conjugate [CharZero F] (hsc : IsSimplyConnected D) (hqs : IsQuasiSplit D)
    (w : Geom D) {S : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
    (j : S ⟶ overClosure D) (hS : IsTorus S) (hj : IsClosedSubgroup j)
    (hcent : ∀ {Z : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
      (c : Z ⟶ (overClosure D).X),
      c * (toUnit Z ≫ (geomEquiv D).symm w) = (toUnit Z ≫ (geomEquiv D).symm w) * c →
        ∃ s : Z ⟶ S.X, s ≫ j.hom.hom = c)
    (hstab : ∀ σ : Gal F, IsConj (σ • w) w) :
    ∃ x : Geom D, ∀ σ : Gal F, σ • (x * w * x⁻¹) = x * w * x⁻¹ := by
  have : IsGalois F (AlgebraicClosure F) := ⟨⟩
  have hG := hqs.isConnectedReductive
  have : IsAffineHom D.X.hom := hG.isAffineHom
  have : Smooth D.X.hom := hG.smooth
  obtain ⟨V, ρ, hinv, hsep, hrat⟩ := quasiSplitSteinbergQuotient F D hsc hqs
  -- The point `w ≫ ρ` of the class quotient is fixed by the Galois group.
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      TorusDensity.specGal σ ≫ (w ≫ ρ).left = (w ≫ ρ).left := by
    intro σ
    obtain ⟨u, hu⟩ := isConj_iff.mp (hstab σ)
    change u * D.affinePointMap
      (CommAlgCat.ofHom (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)) w * u⁻¹ = w at hu
    have h1 := hinv u (D.affinePointMap
      (CommAlgCat.ofHom (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)) w)
    rw [hu, affinePointMap_apply] at h1
    have h2 := congrArg CommaMorphism.left h1
    simp only [Over.comp_left] at h2
    rw [Over.comp_left]
    refine Eq.trans ?_ h2.symm
    rw [Category.assoc]
    rfl
  obtain ⟨v, hv⟩ := exists_rationalPoint_of_fixed V (w ≫ ρ).left (Over.w (w ≫ ρ)) hfix
  have hvz : toUnit _ ≫ v = w ≫ ρ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, ← hv]
    congr 1
  -- Steinberg's rationality and the fibres of the class quotient.
  obtain ⟨x, hx⟩ := hrat v (AlgebraicClosure F) w _ _ hS hj hcent hvz
  obtain ⟨E, _, _, q, g, hg⟩ := hsep (AlgebraicClosure F) (toUnit _ ≫ x) w _ _ hS hj hcent
    (by rw [Category.assoc, hx]; exact hvz)
  obtain ⟨g', hg'⟩ := exists_conj_of_extension (AlgebraicClosure F) x w E q g hg
  let g₀ : Geom D := g'
  let y : Geom D := toUnit _ ≫ x
  have hy : g₀ * y * g₀⁻¹ = w := hg'
  refine ⟨g₀⁻¹, ?_⟩
  intro σ
  have hw : g₀⁻¹ * w * (g₀⁻¹)⁻¹ = y := by rw [← hy]; group
  rw [hw]
  change D.affinePointMap (CommAlgCat.ofHom
    (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)) _ = _
  rw [affinePointMap_apply]
  change _ ≫ (toUnit _ ≫ x) = toUnit _ ≫ x
  rw [← Category.assoc]
  exact congrArg (· ≫ x) (toUnit_unique _ _)

variable {H C : GroupScheme (Spec (CommRingCat.of F))}

/-- Map on geometric points. -/
abbrev pts (d : D ⟶ H) : Geom D →* Geom H :=
  D.affinePointsTarget d (CommAlgCat.of F (AlgebraicClosure F))

theorem pts_smul (d : D ⟶ H) (σ : Gal F) (e : Geom D) :
    σ • pts d e = pts d (σ • e) :=
  DFunLike.congr_fun (D.affinePointsTarget_naturality d
    (CommAlgCat.ofHom (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))) e

/-- The exponent of a finite central kernel removes the ambiguity of a lift.
In particular a conjugacy relation downstairs lifts after taking this power. -/
theorem lift_power {π : C ⟶ D} (hπ : IsCentralIsogeny π) :
    ∃ n : ℕ, 0 < n ∧ ∀ e : Geom D, ∃ y : Geom C, pts π y = e ^ n ∧
      ∀ σ : Gal F, IsConj (σ • e) e → IsConj (σ • y) y := by
  let s := algebraBaseMap F (AlgebraicClosure F)
  have : Finite (pts π).ker := hπ.isIsogeny.finite_ker_pointsHom s
  let n := Nat.card (pts π).ker
  have hpow (a b : Geom C) (h : pts π a = pts π b) : a ^ n = b ^ n := by
    have hk : a * b⁻¹ ∈ (pts π).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    have hcen := hπ.mem_center_of_comp_eq_one
      (x := a * b⁻¹) (MonoidHom.mem_ker.mp hk)
    have hcomm : Commute (a * b⁻¹) b := commute_of_mem_center hcen b
    have hone : (⟨_, hk⟩ : (pts π).ker) ^ n = 1 := pow_card_eq_one'
    have hk' : (a * b⁻¹) ^ n = 1 := congrArg Subtype.val hone
    simpa only [inv_mul_cancel_right, hk', one_mul] using hcomm.mul_pow n
  have hsurj : Function.Surjective (pts π) := hπ.isIsogeny.pointsHom_surjective s
  refine ⟨n, Nat.card_pos, ?_⟩
  intro e
  obtain ⟨y, rfl⟩ := hsurj e
  refine ⟨y ^ n, map_pow _ _ _, ?_⟩
  intro σ hσ
  obtain ⟨g, hg⟩ := isConj_iff.mp hσ
  obtain ⟨v, rfl⟩ := hsurj g
  apply isConj_iff.mpr
  refine ⟨v, ?_⟩
  have hs : σ • (y ^ n) = (σ • y) ^ n :=
    map_pow (MulDistribMulAction.toMonoidHom (Geom C) σ) y n
  rw [hs, ← conj_pow]
  apply hpow
  rw [map_mul, map_mul, map_inv, ← pts_smul, hg]

open Elliptic.TwistedTorusAlgebra in
/-- A stable class in `H` has a power which is a rational central factor
times the image of a stable class in the simply connected cover. The power
can be chosen before the class. -/
theorem stable_decomposition {d : D ⟶ H} {π : C ⟶ D}
    (hp : IsSimplyConnectedDerivedCover d π) :
    ∃ (Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ H) (N : ℕ),
      0 < N ∧ IsCentral z ∧ ∀ w : Geom H,
      (∀ σ : Gal F, ∃ g : Geom H, σ • w = g * w * g⁻¹) →
      ∃ (a : Geom Z) (y : Geom C), w ^ N = pts z a * pts (π ≫ d) y ∧
        (∀ σ : Gal F, σ • a = a) ∧ ∀ σ : Gal F, IsConj (σ • y) y := by
  obtain ⟨Z, z, m, hm, hz, hzcl, hsurj, hker⟩ :=
    exists_centralTorus_decomposition (AlgebraicClosure F) hp.isConnectedReductive
      hp.isDerivedSubgroup
  obtain ⟨n, hn, hlift⟩ := lift_power hp.isSimplyConnectedCover.isCentralIsogeny
  have hcent : ∀ a g, pts z a * g = g * pts z a :=
    fun a g => (commute_of_mem_center (hz _ a) g).eq
  have : Mono z.hom.hom.left := hzcl.mono
  have : Mono z.hom.hom := Over.mono_of_mono_left _
  have hcomm : ∀ a b : Geom Z, a * b = b * a := by
    intro a b
    apply (cancel_mono z.hom.hom).1
    change pts z (a * b) = pts z (b * a)
    rw [map_mul, map_mul, hcent]
  have : Mono d.hom.hom.left := hp.isDerivedSubgroup.1.mono
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have hinj : Function.Injective (pts d) := fun _ _ h => (cancel_mono d.hom.hom).1 h
  refine ⟨Z, z, m * n, Nat.mul_pos hm hn, hz, ?_⟩
  intro w hw
  obtain ⟨a, e, rfl⟩ := hsurj w
  have hstable (σ : Gal F) : (σ • a) ^ m = a ^ m ∧
      ∃ e' : Geom D, σ • (e ^ m) = e' * e ^ m * e'⁻¹ := by
    obtain ⟨g, hg⟩ := hw σ
    exact stable_pow (fun σ : Gal F => MulDistribMulAction.toMonoidHom (Geom H) σ)
      (fun σ : Gal F => MulDistribMulAction.toMonoidHom (Geom Z) σ)
      (fun σ : Gal F => MulDistribMulAction.toMonoidHom (Geom D) σ)
      (pts z) (pts d) (pts_smul z) (pts_smul d) hcent hcomm hsurj hinj m hker a e σ g hg
  obtain ⟨y, hy, hys⟩ := hlift (e ^ m)
  refine ⟨a ^ (m * n), y, ?_, ?_, ?_⟩
  · change (pts z a * pts d e) ^ (m * n) = _
    rw [mul_pow_of_central (pts z) (pts d) hcent, pow_mul e, ← hy]
    exact congrArg (pts z (a ^ (m * n)) * ·) (Category.assoc y π.hom.hom d.hom.hom)
  · intro σ
    have hs : σ • (a ^ (m * n)) = (σ • a) ^ (m * n) :=
      map_pow (MulDistribMulAction.toMonoidHom (Geom Z) σ) a (m * n)
    rw [hs, pow_mul, (hstable σ).1, pow_mul]
  · intro σ
    apply hys
    obtain ⟨v, hv⟩ := (hstable σ).2
    exact (isConj_iff.mpr ⟨v, hv.symm⟩).symm

end Langlands.Stabilization.TwistedElliptic.TorusTransfer

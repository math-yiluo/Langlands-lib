import Langlands.GroupScheme.Reductive.InvariantIdealLift
import Langlands.GroupScheme.FlagDualLineNeighbourhood
import Langlands.GroupScheme.Products
import Langlands.GroupScheme.HomConjugacy
import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit

/-! # Lifting separators along the graph of a twist -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.OrbitSeparation

open GroupScheme GroupScheme.InvariantPowerLift Endoscopy.SimultaneousTransfer

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

abbrev Sections (X : Over (Spec (CommRingCat.of k))) :=
  ((algΓ (CommRingCat.of k)).obj X).unop

/-- Invariant lifting in a subalgebra presented by a homomorphism `π`.
The given space of lifts has zero value under `ψ` and translation does not
change the value under `φ`. -/
private theorem lift_separator [IsAlgClosed k]
    {H J : GroupScheme (Spec (CommRingCat.of k))} [Smooth H.X.hom] [IsAffine J.X.left]
    (i : H ⟶ J) (hH : IsGeometricallyReductive H)
    {A : Type u} [CommRing A] [Algebra k A] (π : A →ₐ[k] Sections J.X)
    (W : Submodule k A) (φ ψ : Sections J.X →ₐ[k] k)
    (hW : ∀ (h : rationalPoints H) (a : A), a ∈ W →
      ∃ b ∈ W, π b = rightTranslation i h (π a) ∧ φ (π b) = φ (π a))
    (hψ : ∀ a ∈ W, ψ (π a) = 0) (s : A) (hs : s ∈ W) (hsφ : φ (π s) = 1) :
    ∃ t : A, HomogeneousQuotientFromEmbedding.IsRightInvariant i (π t) ∧
      ψ (π t) = 0 ∧ φ (π t) = 1 := by
  let _ := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
    k H.X.left H.X.hom
  let V := W.map π.toLinearMap
  have hV : ∀ (h : rationalPoints H) (z : Sections J.X), z ∈ V →
      rightTranslation i h z ∈ V ∧ φ (rightTranslation i h z) = φ z := by
    rintro h z ⟨a, ha, rfl⟩
    obtain ⟨b, hb, he, hv⟩ := hW h a ha
    exact ⟨⟨b, hb, he⟩, (congrArg φ he.symm).trans hv⟩
  obtain ⟨d, ρ, f, v, hf, hfV, hv⟩ := exists_covariantFamily_in_submodule i V
    (fun h z hz => (hV h z hz).1) (π s) ⟨s, hs, rfl⟩
  let c : Fin d → k := fun j => φ (f j)
  have hc : c ≠ 0 := by
    intro hz
    have hf0 : ∀ j, φ (f j) = 0 := fun j => congrFun hz j
    have he := congrArg φ hv
    rw [familyLinearMap_apply, map_sum, hsφ] at he
    simp only [map_smul, hf0, smul_zero, Finset.sum_const_zero] at he
    exact zero_ne_one he
  have hfix : ρ.dual.IsFixedVector c :=
    hf.dual_fixed_of_scalar_images φ c (fun _ => rfl) (fun h j => (hV h _ (hfV j)).2)
  obtain ⟨e, F, he, hF, hi, hFc⟩ :=
    MatrixRepresentation.exists_normalized_transpose_invariant hH ρ c hc hfix
  choose g hg hgf using (show ∀ j, ∃ a ∈ W, π a = f j from hfV)
  have heval : π (MvPolynomial.aeval g F) = MvPolynomial.aeval f F := by
    rw [MvPolynomial.comp_aeval_apply, show (fun j => π (g j)) = f from funext hgf]
  refine ⟨MvPolynomial.aeval g F, ?_, ?_, ?_⟩ <;> rw [heval]
  · exact isRightInvariant_eval₂ i ρ f hf F hi
  · simpa only [zero_pow he.ne'] using map_aeval_eq_pow ψ f hF c hFc 0
      (fun j => by rw [← hgf j, hψ _ (hg j), mul_zero])
  · simpa only [one_pow] using map_aeval_eq_pow φ f hF c hFc 1
      (fun j => by rw [mul_one]; rfl)

variable {X Y Z : Over (Spec (CommRingCat.of k))}

/-- Pullback of sections as an algebra map. -/
def pull (p : X ⟶ Y) : Sections Y →ₐ[k] Sections X :=
  ((algΓ (CommRingCat.of k)).map p).unop.hom

/-- Evaluation of sections as an algebra map. -/
def value (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) : Sections X →ₐ[k] k where
  toRingHom := rationalEval x
  commutes' := rationalEval_scalarMap x

theorem pull_comp (p : X ⟶ Y) (q : Y ⟶ Z) (s : Sections Z) :
    pull p (pull q s) = pull (p ≫ q) s := by
  change p.left.appTop (q.left.appTop s) = (p.left ≫ q.left).appTop s
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem value_pull (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (p : X ⟶ Y) (s : Sections Y) : value x (pull p s) = value (x ≫ p) s := by
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (pull_comp x p s)

variable {G : GroupScheme (Spec (CommRingCat.of k))} (θ : G ≅ G)

private def difference (G : GroupScheme (Spec (CommRingCat.of k))) : (G ⊗ G).X ⟶ G.X :=
  (fst G.X G.X)⁻¹ * snd G.X G.X

private theorem section_difference {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ G.X) :
    lift (1 : T ⟶ G.X) x ≫ difference G = x := by
  simp only [difference, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, inv_one, one_mul]

private def graph : G ⟶ G ⊗ G := lift (𝟙 G) θ.hom

private theorem graph_difference {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ (G ⊗ G).X) (g : T ⟶ G.X) :
    (x * (g ≫ (graph θ).hom.hom)) ≫ difference G =
      g⁻¹ * (x ≫ difference G) * (g ≫ θ.hom.hom.hom) := by
  change (x * (g ≫ lift (𝟙 G.X) θ.hom.hom.hom)) ≫ difference G = _
  simp only [difference, MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_comp,
    Category.assoc, lift_fst, lift_snd, Category.comp_id, mul_inv_rev, mul_assoc]

private def translate (g : rationalPoints G) : G.X ⟶ G.X :=
  (G.constantPoint g G.X)⁻¹ * 𝟙 G.X * (G.constantPoint g G.X ≫ θ.hom.hom.hom)

private theorem translate_apply {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ G.X) (g : rationalPoints G) :
    x ≫ translate θ g = (G.constantPoint g T)⁻¹ * x * (G.constantPoint g T ≫ θ.hom.hom.hom) := by
  simp only [translate, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    ← Category.assoc, constantPoint_naturality]

private theorem value_translate (x g : rationalPoints G) (s : Sections G.X) :
    value x (pull (translate θ g) s) = value ((rationalTwist θ).conj g x) s := by
  rw [value_pull, translate_apply, constantPoint_self]
  rfl

private theorem pull_translate (g : rationalPoints G) (s : Sections G.X) :
    pull (difference G) (pull (translate θ g) s) =
      rightTranslation (graph θ) g (pull (difference G) s) := by
  let J := G ⊗ G
  change _ = pull (𝟙 J.X * (toUnit J.X ≫ g ≫ (graph θ).hom.hom)) (pull (difference G) s)
  rw [pull_comp, pull_comp, translate_apply, ← Category.assoc (toUnit J.X),
    graph_difference, Category.id_comp]
  rfl

/-- Vanishing on the orbit of `p` and constancy on the orbit of `r`. -/
private def orbitSpace (p r : rationalPoints G) : Submodule k (Sections G.X) where
  carrier := {s | (∀ g, value ((rationalTwist θ).conj g p) s = 0) ∧
    ∀ g, value ((rationalTwist θ).conj g r) s = value r s}
  zero_mem' := ⟨fun _ => map_zero _, fun _ => (map_zero _).trans (map_zero _).symm⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun g => by rw [map_add, ha, hb, add_zero],
      fun g => by rw [map_add, ha', hb', map_add]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨fun g => by rw [map_smul, ha, smul_zero],
      fun g => by rw [map_smul, ha', map_smul]⟩

private theorem translate_mem (p r g : rationalPoints G) (s : Sections G.X)
    (hs : s ∈ orbitSpace θ p r) : pull (translate θ g) s ∈ orbitSpace θ p r := by
  constructor
  · intro h
    rw [value_translate, ← Endoscopy.TwistedSpace.conj_mul]
    exact hs.1 _
  · intro h
    rw [value_translate, value_translate, ← Endoscopy.TwistedSpace.conj_mul]
    exact (hs.2 _).trans (hs.2 _).symm

/-- If two twisted orbits are separated by a regular function, some
all-test invariant regular function also separates them. -/
theorem invariant_separator [IsAlgClosed k] [Smooth G.X.hom] [IsAffine G.X.left]
    (hG : IsGeometricallyReductive G) (p r : rationalPoints G) (s : Sections G.X)
    (hp : ∀ g, value ((rationalTwist θ).conj g p) s = 0)
    (hr : ∀ g, value ((rationalTwist θ).conj g r) s = 1) :
    ∃ t : Sections G.X, value p t = 0 ∧ value r t = 1 ∧
      ∀ (T : Over (Spec (CommRingCat.of k))) (x g : T ⟶ G.X),
        pull (g⁻¹ * x * (g ≫ θ.hom.hom.hom)) t = pull x t := by
  let _ : IsAffine (G ⊗ G).X.left := by
    change IsAffine (Limits.pullback G.X.hom G.X.hom)
    infer_instance
  have hone (x : rationalPoints G) : (rationalTwist θ).conj 1 x = x := by
    rw [Endoscopy.TwistedSpace.conj, inv_one, Endoscopy.TwistedSpace.one_left,
      Endoscopy.TwistedSpace.right_one]
  have hr' : value r s = 1 := by simpa only [hone] using hr 1
  let v := fun x : rationalPoints G => value (X := (G ⊗ G).X) (lift (1 : rationalPoints G) x)
  have hv (x : rationalPoints G) (a : Sections G.X) :
      v x (pull (difference G) a) = value x a := by
    dsimp only [v]
    rw [value_pull, section_difference]
  have hW : ∀ (g : rationalPoints G) (a : Sections G.X), a ∈ orbitSpace θ p r →
      ∃ b ∈ orbitSpace θ p r, pull (difference G) b =
        rightTranslation (graph θ) g (pull (difference G) a) ∧
          v r (pull (difference G) b) = v r (pull (difference G) a) := by
    intro g a ha
    refine ⟨_, translate_mem θ p r g a ha, pull_translate θ g a, ?_⟩
    rw [hv, hv, value_translate]
    exact ha.2 g
  have hzero : ∀ a ∈ orbitSpace θ p r, v p (pull (difference G) a) = 0 := by
    intro a ha
    rw [hv]
    simpa only [hone] using ha.1 1
  obtain ⟨t, ht, ht0, ht1⟩ := lift_separator (graph θ) hG (pull (difference G))
    (orbitSpace θ p r) (v r) (v p) hW hzero s ⟨hp, fun g => (hr g).trans hr'.symm⟩
    ((hv r s).trans hr')
  refine ⟨t, (hv p t).symm.trans ht0, (hv r t).symm.trans ht1, ?_⟩
  intro T x g
  let z : T ⟶ (G ⊗ G).X := lift (1 : T ⟶ G.X) x
  have he := ht T z g
  change pull (z * (g ≫ (graph θ).hom.hom)) (pull (difference G) t) =
    pull z (pull (difference G) t) at he
  rw [pull_comp, pull_comp, graph_difference, show z ≫ difference G = x from section_difference x] at he
  exact he

end Langlands.Stabilization.TwistedElliptic.OrbitSeparation

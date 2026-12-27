import Langlands.Stabilization.TwistedElliptic.ChangeRepresentative

/-! # Right translation and the ambient class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i} {P : AdelicPair R}
  (ha : LiftedConjugationStatement.{u})

namespace AdelicPair

/-- Conjugation by a point in the enlarged ambient torus, lifted to the cover. -/
def torusAction (P : AdelicPair R) (t : WidePoints P.T.toGrp) :
    WidePoints R.CG →* WidePoints R.CG :=
  (P.ambient_action ha).act (wideMap P.t t) (Subgroup.mem_top _)

theorem torusAction_project (t : WidePoints P.T.toGrp) (Y : WidePoints R.CG) :
    wideMap P.ambientCover (P.torusAction ha t Y) =
      wideMap P.t t * wideMap P.ambientCover Y * (wideMap P.t t)⁻¹ :=
  P.ambient_project _ _ _ ((P.ambient_action ha).spec _ _ Y)

variable (hT : ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
  LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))

include hT in
theorem torusAction_fixed (t : WidePoints P.T.toGrp) (v : WidePoints R.Tsc.toGrp) :
    P.torusAction ha t (wideMap R.tsc v) = wideMap R.tsc v :=
  (P.ambient_action ha).of_rel (Subgroup.mem_top _) (hT _ ⟨t, rfl⟩ v)

/-- When the acting point changes by a projected torus element, the action changes by
inner conjugation on the cover. -/
theorem torusAction_twist (t : WidePoints P.T.toGrp) (Y : WidePoints R.CG)
    (b : WidePoints P.H) (v : WidePoints R.Tsc.toGrp) (σ : Gal F)
    (e : b * action P.H σ (wideMap P.t t) =
      wideMap P.ambientCover (wideMap R.tsc v) * wideMap P.t t) :
    (P.ambient_action ha).act b (Subgroup.mem_top _) (action R.CG σ (P.torusAction ha t Y)) =
      wideMap R.tsc v * P.torusAction ha t (action R.CG σ Y) * (wideMap R.tsc v)⁻¹ := by
  let M := P.ambient_action ha
  have he := M.comp_eq (Subgroup.mem_top _) (Subgroup.mem_top _) (Subgroup.mem_top _)
    (Subgroup.mem_top _) e (action R.CG σ Y)
  rw [← M.gal, M.inner] at he
  exact he

theorem map_ambient_point (P : AdelicPair R) {g : AdelicGroupPoints F G} {Y : WidePoints R.CG}
    {s : WidePoints R.T.toGrp} (hg : extend G g = wideMap (R.πG ≫ R.dG) Y * wideMap R.t s) :
    wideMap P.j (extend G g) = wideMap P.ambientCover Y * wideMap P.t (wideMap P.incl s) := by
  rw [hg, map_mul, ← wideMap_comp, ← wideMap_comp, ← wideMap_comp, P.incl_spec,
    Category.assoc, ambientCover]

namespace Factors

variable {x : WidePoints P.H} (B : P.Factors x) {g : AdelicGroupPoints F G}
  {Y : WidePoints R.CG} {s : WidePoints R.T.toGrp}
  (hg : extend G g = wideMap (R.πG ≫ R.dG) Y * wideMap R.t s)

/-- Move the new cover factor past the old torus factor by lifted conjugation. -/
def rightTranslate : P.Factors (x * wideMap P.j (extend G g)) where
  X := B.X * P.torusAction ha B.t Y
  t := B.t * wideMap P.incl s
  point_eq := by
    rw [P.map_ambient_point hg, map_mul, torusAction_project, map_mul]
    refine (congrArg (· * _) B.point_eq).trans ?_
    group
  k := B.k
  s := B.s
  k_cont := B.k_cont
  s_cont := B.s_cont
  discrepancy_eq σ := by
    rw [map_mul, ← wideMap_action, action_extend, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel_right]
    exact B.discrepancy_eq σ

variable {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} {w w' : Gal F → WidePoints R.Tsc.toGrp}

theorem toral_twist (h : B.Defects d w) (σ : Gal F) :
    B.toral σ * action P.H σ (wideMap P.t B.t) =
      wideMap P.ambientCover (wideMap R.tsc (w σ)) * wideMap P.t B.t := by
  let : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  have ht := LiftedCocycle.toral_action (T' := Points P.T (GeomAdeles F))
    (T := Points R.Tsc (GeomAdeles F)) (tor := B.toral) (w := w)
    (stor := fun σ => wideMap P.s (B.s σ)) P.ambient_project P.map_lift P.map_tsc
    (wideMap_action P.ambientCover) (wideMap_action P.t) (InnerAbCore.wideMap_injective P.t)
    B.point_eq B.discrepancy_eq B.toral_eq h.2 σ
  rw [← wideMap_action, ht, map_mul, map_mul, map_inv, B.toral_eq, P.map_tsc]
  group

include hT in
theorem rightTranslate_defects (h : B.Defects d w)
    (hw' : ∀ σ, Y = action R.CG σ Y * wideMap R.tsc (w' σ)) :
    (B.rightTranslate ha hg).Defects d (w * w') := by
  refine ⟨h.1, ?_⟩
  intro σ
  obtain ⟨z, hz, ez⟩ := h.2 σ
  let M := P.ambient_action ha
  have hY := congrArg (P.torusAction ha B.t) (hw' σ)
  rw [map_mul, torusAction_fixed ha hT] at hY
  have he := P.torusAction_twist ha B.t Y _ _ _ (B.toral_twist h σ)
  refine ⟨z * M.act (B.toral σ) (Subgroup.mem_top _)
    (action R.CG σ (P.torusAction ha B.t Y)), ?_, ?_⟩
  · change LiftedConjugation _ _ _ (action R.CG σ (B.X * P.torusAction ha B.t Y)) _
    rw [map_mul]
    exact M.2.1 _ (Subgroup.mem_top _) _ _ _ _ hz (M.spec _ _ _)
  · dsimp only [rightTranslate, Pi.mul_apply, M]
    rw [he, map_mul, ez, hY]
    group

theorem rightTranslate_triple :
    (B.rightTranslate ha hg).triple d (w * w') =
      B.triple d w * R.fromAmbient.triples (1, w', s) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change d = d * 1
    exact (mul_one d).symm
  · rfl
  · change wideMap P.v (B.t * wideMap P.incl s) = wideMap P.v B.t * wideMap R.v s
    rw [map_mul, ← wideMap_comp, P.v_spec]

end Factors

include ha hT in
theorem CosetClass.translate {c c' : AdelicCoset i} {g : AdelicGroupPoints F G}
    {z : R.AdelicH0} {a : R.AmbientH0} (hc : c.IsTranslate g c') (hz : P.CosetClass c z)
    (ha' : R.HasAmbientAb g a) : P.CosetClass c' (z * R.fromAmbient.onH0 a) := by
  obtain ⟨x, hx, B, d, w, h, hh, rfl⟩ := hz
  obtain ⟨Y, s, w', hg, hw', h', rfl⟩ := ha'
  refine ⟨_, P.presents_translate hx hc, B.rightTranslate ha hg, d, w * w',
    B.rightTranslate_defects ha hT hg h hw', ?_, ?_⟩
  · rw [B.rightTranslate_triple]
    exact mul_mem hh (R.fromAmbient.cycles ⟨_, h'⟩).property
  · change _ = _ * R.tori.adelic.classOf (R.fromAmbient.cycles ⟨_, h'⟩)
    rw [← map_mul]
    apply congrArg R.tori.adelic.classOf
    exact Subtype.ext (B.rightTranslate_triple ha hg)

end AdelicPair

namespace TorusResolution

include ha in
theorem hasAb_translate
    (hT : ∀ (P : AdelicPair R), ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
      LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))
    {c c' : AdelicCoset i} {g : AdelicGroupPoints F G} {z : R.AdelicH0} {a : R.AmbientH0}
    (hc : c.IsTranslate g c') (hz : R.HasAb c z) (ha' : R.HasAmbientAb g a) :
    R.HasAb c' (z * R.fromAmbient.onH0 a) := by
  obtain ⟨P, hP⟩ := (AdelicPair.hasAb_iff c z).mp hz
  exact ⟨P, hP.translate ha (hT P) hc ha'⟩

variable (hT : ∀ b ∈ (wideMap P.t).range, ∀ v : WidePoints R.Tsc.toGrp,
  LiftedConjugation P.ambientCover (center P.H) b (wideMap R.tsc v) (wideMap R.tsc v))

include ha hT in
theorem hasAmbientAb_mul {g g' : AdelicGroupPoints F G} {z z' : R.AmbientH0}
    (hz : R.HasAmbientAb g z) (hz' : R.HasAmbientAb g' z') :
    R.HasAmbientAb (g * g') (z * z') := by
  obtain ⟨X, t, w, hg, hw, hc, rfl⟩ := hz
  obtain ⟨Y, s, w', hg', hw', hc', rfl⟩ := hz'
  have hmul : ((1, w * w', t * s) : R.ambient.Triples) = (1, w, t) * (1, w', s) := by
    refine Prod.ext ?_ rfl
    exact (one_mul 1).symm
  refine ⟨X * P.torusAction ha (wideMap P.incl t) Y, t * s, w * w', ?_, ?_, ?_, ?_⟩
  · let : Mono P.j.hom.hom := P.closedJ.mono_overHom
    apply InnerAbCore.wideMap_injective P.j
    rw [map_mul, map_mul, P.map_ambient_point hg, P.map_ambient_point hg', map_mul,
      ← wideMap_comp (R.πG ≫ R.dG) P.j, ← wideMap_comp R.t P.j, ← P.incl_spec, wideMap_comp P.incl,
      Category.assoc, ← AdelicPair.ambientCover, map_mul, AdelicPair.torusAction_project,
      map_mul, map_mul]
    group
  · intro σ
    have ht : action R.T.toGrp σ t = wideMap R.r (w σ) * t := hc.2.2.2.2 σ
    have he := P.torusAction_twist ha (wideMap P.incl t) Y (wideMap P.ambientCover 1)
      (w σ) σ (by rw [map_one, one_mul, ← wideMap_action, ← wideMap_action, ht, map_mul,
        map_mul, P.map_tsc, wideMap_comp])
    rw [(P.ambient_action ha).inner, one_mul, inv_one, mul_one] at he
    have hY := congrArg (P.torusAction ha (wideMap P.incl t)) (hw' σ)
    rw [map_mul, AdelicPair.torusAction_fixed ha hT] at hY
    rw [map_mul, he, Pi.mul_apply, map_mul]
    conv_lhs => rw [hw σ, hY]
    group
  · exact (congrArg (fun D : R.ambient.Triples => D ∈ R.ambient.cycles) hmul).mpr
      (mul_mem hc hc')
  · rw [← map_mul]
    exact congrArg R.ambient.classOf (Subtype.ext hmul)

include ha hT in
theorem exists_ambientHom
    (hdec : ∀ x : WidePoints G, ∃ (X : WidePoints R.CG) (t : WidePoints R.T.toGrp),
      x = wideMap (R.πG ≫ R.dG) X * wideMap R.t t) :
    ∃ a : AdelicGroupPoints F G →* R.AmbientH0, ∀ g z, R.HasAmbientAb g z ↔ a g = z := by
  choose a h using fun g => (R.existsUnique_hasAmbientAb hdec g).exists
  have hm : ∀ g g', a (g * g') = a g * a g' := fun g g' =>
    R.hasAmbientAb_unique (h _) (hasAmbientAb_mul ha hT (h g) (h g'))
  refine ⟨MonoidHom.mk' a hm, fun g z => ⟨fun hz => R.hasAmbientAb_unique (h g) hz, ?_⟩⟩
  rintro rfl
  exact h g

end TorusResolution
end Langlands.Stabilization.TwistedElliptic

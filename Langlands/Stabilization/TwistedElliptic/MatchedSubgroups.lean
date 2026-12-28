import Langlands.Stabilization.TwistedElliptic.TestMatching
import Langlands.Stabilization.TwistedElliptic.AdelicPairTori

/-! # Subgroups, quotient coordinates and lifted conjugations of matched points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  {U V W : Over (Spec (CommRingCat.of F))}

namespace TestIso

/-- Compatibility of a pair of test isomorphisms with two group maps. -/
def Square (a : TestIso I J) (e : TestIso G H) (i : I ⟶ G) (j : J ⟶ H) : Prop :=
  ∀ ⦃U : Over (Spec (CommRingCat.of F))⦄ (u : U ⟶ geomAdelicSpec F) (g : U ⟶ I.X),
    e.atTest u (g ≫ i.hom.hom) = a.atTest u g ≫ j.hom.hom

theorem Square.identifies {a : TestIso I J} {e : TestIso G H} {i : I ⟶ G} {j : J ⟶ H}
    (h : a.Square e i j) : e.Identifies i j := by
  intro U u g
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, (h u b).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := (a.atTest u).surjective b
    exact ⟨b, (e.atTest u).injective ((h u b).trans hb)⟩

namespace Matches

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {T : TorusResolution i} {R : TorusResolution j}
  {Q : AdelicPair T} {P : AdelicPair R} {e : TestIso G H}
  {u : U ⟶ geomAdelicSpec F} {x : U ⟶ Q.H.X} {y : U ⟶ P.H.X}
  {a : TestIso T.T.toGrp R.T.toGrp} {c : TestIso T.V.toGrp R.V.toGrp}

theorem stable (h : e.Matches Q P u x y) (hi : e.Identifies i j) :
    x ∈ (SubgroupFunctor.range Q.a).carrier U ↔ y ∈ (SubgroupFunctor.range P.a).carrier U := by
  let : Mono Q.a.hom.hom := Q.closedA.mono_overHom
  let : Mono P.a.hom.hom := P.closedA.mono_overHom
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := Q.local_part x
  have he := hg.stable_iff.trans ((hi _ _).trans (h p g hg).stable_iff.symm)
  constructor
  · intro hx
    exact SubgroupFunctor.isFppfLocal_range P.a _ _ p hf hs hl y
      (he.mp ((SubgroupFunctor.range Q.a).comp_mem p hx))
  · intro hy
    exact SubgroupFunctor.isFppfLocal_range Q.a _ _ p hf hs hl x
      (he.mpr ((SubgroupFunctor.range P.a).comp_mem p hy))

theorem toral (h : e.Matches Q P u x y) (ht : a.Square e T.t R.t)
    (hx : x ∈ (SubgroupFunctor.range Q.t).carrier U) :
    y ∈ (SubgroupFunctor.range P.t).carrier U := by
  let : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := Q.local_part x
  apply SubgroupFunctor.isFppfLocal_range P.t _ _ p hf hs hl
  exact (h p g hg).toral_iff.mpr ((ht.identifies _ _).mp
    (hg.toral_iff.mp ((SubgroupFunctor.range Q.t).comp_mem p hx)))

theorem quotient {s : U ⟶ Q.T.toGrp.X} {t : U ⟶ P.T.toGrp.X}
    (h : e.Matches Q P u (s ≫ Q.t.hom.hom) (t ≫ P.t.hom.hom))
    (ht : a.Square e T.t R.t) (hv : a.Square c T.v R.v) :
    t ≫ P.v.hom.hom = c.atTest u (s ≫ Q.v.hom.hom) := by
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := Q.local_part (s ≫ Q.t.hom.hom)
  have hg' := h p g hg
  rw [← Category.assoc] at hg hg'
  obtain ⟨r, hr⟩ := SubgroupFunctor.mem_range.mp (hg.toral_iff.mp ⟨_, rfl⟩)
  rw [← hr] at hg hg'
  rw [ht] at hg'
  have : Epi p := Over.epi_of_epi_left p
  apply (cancel_epi p).mp
  rw [c.natural, ← Category.assoc, ← Category.assoc, hg.quotient, hg'.quotient, hv]

private theorem commute_j (h : e.Matches Q P u x y) (b : U ⟶ G.X)
    (hx : Commute x (b ≫ Q.j.hom.hom)) : Commute y (e.atTest u b ≫ P.j.hom.hom) := by
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := Q.local_part x
  have : Epi p := Over.epi_of_epi_left p
  have he := congrArg (p ≫ ·) hx.eq
  rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc] at he
  rw [commute_iff_eq, ← cancel_epi p, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, e.natural]
  exact ((h p g hg).commute_iff _).mpr (((hg.commute_iff _).mp he).map _)

private theorem commute_of_tests (h : e.Matches Q P u x y) (b : U ⟶ P.H.X)
    (hx : ∀ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U) (g : V ⟶ G.X),
      P.HasPart (p ≫ b) (e.atTest (p ≫ u) g) → Commute (p ≫ x) (g ≫ Q.j.hom.hom)) :
    Commute y b := by
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := P.local_part b
  obtain ⟨g, rfl⟩ := (e.atTest (p ≫ u)).surjective g
  have : Epi p := Over.epi_of_epi_left p
  have he := (h.pull p).commute_j g (hx V p g hg)
  have hc := (commute_of_mem_center (P.central V hg) (p ≫ y)).symm
  rw [commute_iff_eq, ← cancel_epi p, MonObj.comp_mul, MonObj.comp_mul]
  simpa only [inv_mul_cancel_right] using (hc.mul_right he).eq

theorem central (h : e.Matches Q P u x y) (hx : x ∈ (center Q.H).carrier U) :
    y ∈ (center P.H).carrier U := by
  intro V p b
  apply (h.pull p).commute_of_tests b
  intro W q g _
  rw [← Category.assoc]
  exact hx W (q ≫ p) _

theorem centralizes (h : e.Matches Q P u x y) (hi : e.Identifies i j)
    (hx : x ∈ (SubgroupFunctor.range Q.a).centralizer.carrier U) :
    y ∈ (SubgroupFunctor.range P.a).centralizer.carrier U := by
  intro V p b hb
  apply (h.pull p).commute_of_tests b
  intro W q g hg
  rw [← Category.assoc]
  exact hx W (q ≫ p) _ ((Q.hasPart_j g).stable_iff.mpr ((hi _ _).mpr
    (hg.stable_iff.mp ((SubgroupFunctor.range P.a).comp_mem q hb))))

variable {b : WidePoints Q.H} {b' : WidePoints P.H}
  {C C' : GroupScheme (Spec (CommRingCat.of F))} {m : C ⟶ G} {n : C' ⟶ H}
  {Z : SubgroupFunctor Q.H} {Z' : SubgroupFunctor P.H} {f : TestIso C C'}

/-- Transfer the local lifting witness itself. The hypothesis on `Z,Z'`
allows either centers or centralizers of the stable subgroups. -/
theorem lifted (h : e.Matches Q P (𝟙 _) b b') (hi : e.Identifies i j) (hf : f.Square e m n)
    (hz : ∀ {U : Over (Spec (CommRingCat.of F))} {p : U ⟶ geomAdelicSpec F}
      {x : U ⟶ Q.H.X} {y : U ⟶ P.H.X}, e.Matches Q P p x y → x ∈ Z.carrier U → y ∈ Z'.carrier U)
    {X Y : WidePoints C} (hc : LiftedConjugation (m ≫ Q.j) Z b X Y) :
    LiftedConjugation (n ≫ P.j) Z' b' (f.wide X) (f.wide Y) := by
  obtain ⟨U, p, k, flat, surj, fp, hZ, he⟩ := hc
  refine ⟨U, p, f.atTest p k, flat, surj, fp, ?_, ?_⟩
  · have hk : e.Matches Q P p (k ≫ (m ≫ Q.j).hom.hom) (f.atTest p k ≫ (n ≫ P.j).hom.hom) := by
      simp only [Grp.comp_hom_hom, ← Category.assoc, ← hf p k]
      exact of_j hi Q P p _
    have hp := h.pull p
    rw [Category.comp_id] at hp
    exact hz (hp.mul hi hk.inv) hZ
  · rw [f.pull_wide, f.pull_wide, he, map_mul, map_mul, map_inv]

end Matches

end TestIso

end Langlands.Stabilization.TwistedElliptic

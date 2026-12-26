import Langlands.Stabilization.TwistedElliptic.InnerAction

/-! # Orbit maps of an inner model on the special space -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

namespace Enlargement.Inner

variable (Y : P.Inner D)

/-- Translation is a right action. -/
theorem acts_acts (x : WidePoints P.H) (g h : AdelicGroupPoints F Y.B) :
    Y.acts (Y.acts x g) h = Y.acts x (g * h) := by
  rw [acts, acts, acts, map_mul, map_mul, mul_assoc]

/-- Translation by the identity is trivial. -/
theorem acts_one (x : WidePoints P.H) : Y.acts x 1 = x := by
  rw [acts, map_one, map_one, mul_one]

/-- Two translates of `x` lie in the same coset of the inner group exactly when the
translating elements have the same image in the orbit of `x`. -/
theorem mk_acts_eq_iff (x : WidePoints P.H) (g h : AdelicGroupPoints F Y.B) :
    (Quotient.mk _ (Y.acts x g) : LeftQuotient (wideMap P.i).range) =
        Quotient.mk _ (Y.acts x h) ↔ Y.orbitMap x g = Y.orbitMap x h := by
  rw [orbitMap, orbitMap, Quotient.eq, Quotient.eq, QuotientGroup.rightRel_apply,
    QuotientGroup.rightRel_apply, mem_stabilizer, acts, acts]
  have : x * Y.wide (extend Y.B h) * (x * Y.wide (extend Y.B g))⁻¹ =
      x * Y.wide (extend Y.B (h * g⁻¹)) * x⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [this]

variable {Y}

/-- The coset of a translate of an admissible point lies in the special space, given the
first clause of `Enlargement.Descent`. -/
theorem acts_mem_space
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x : WidePoints P.H} (hx : P.Admissible D x) (g : AdelicGroupPoints F Y.B)
    (z : WidePoints P.H) (hz : (Quotient.mk _ z : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x g)) : P.Admissible D z := by
  obtain ⟨a, ha⟩ := (hD _).mp (admissible_acts Y hx g)
  exact a.property z (hz.trans ha)

variable (Y)

/-- The orbit map at an admissible point, with values in the special space. -/
def orbitSpace
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x : WidePoints P.H} (hx : P.Admissible D x) : Y.Orbit x → P.Space D :=
  Quotient.lift (fun g => ⟨Quotient.mk _ (Y.acts x g), acts_mem_space hD hx g⟩)
    (fun g h hgh => Subtype.ext ((Y.mk_acts_eq_iff x g h).mpr (Quotient.sound hgh)))

/-- The orbit map sends the class of `g` to the coset of `x ψ₁(g)`. -/
theorem orbitSpace_orbitMap
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x : WidePoints P.H} (hx : P.Admissible D x) (g : AdelicGroupPoints F Y.B) :
    (Y.orbitSpace hD hx (Y.orbitMap x g)).val = Quotient.mk _ (Y.acts x g) :=
  rfl

/-- The orbit map into the special space is injective. -/
theorem orbitSpace_injective
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x : WidePoints P.H} (hx : P.Admissible D x) : Function.Injective (Y.orbitSpace hD hx) := by
  intro a b hab
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  obtain ⟨h, rfl⟩ := Quotient.exists_rep b
  exact (Y.mk_acts_eq_iff x g h).mp (congrArg Subtype.val hab)

/-- A change of representative inside one coset conjugates the stabilizer. -/
theorem mem_stabilizer_of_mk_eq {x x' : WidePoints P.H} {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) (g : AdelicGroupPoints F Y.B) :
    g ∈ Y.stabilizer x' ↔ h * g * h⁻¹ ∈ Y.stabilizer x := by
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ (wideMap P.i).range, x' = i * Y.acts x h := by
    refine ⟨x' * (Y.acts x h)⁻¹, ?_, by group⟩
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact hx.symm)
  rw [mem_stabilizer, mem_stabilizer, acts]
  have : i * (x * Y.wide (extend Y.B h)) * Y.wide (extend Y.B g) *
      (i * (x * Y.wide (extend Y.B h)))⁻¹ =
      i * (x * Y.wide (extend Y.B (h * g * h⁻¹)) * x⁻¹) * i⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [this]
  constructor
  · intro hm
    convert (wideMap P.i).range.mul_mem ((wideMap P.i).range.mul_mem
      ((wideMap P.i).range.inv_mem hi) hm) hi using 1
    group
  · intro hm
    exact (wideMap P.i).range.mul_mem ((wideMap P.i).range.mul_mem hi hm)
      ((wideMap P.i).range.inv_mem hi)

/-- A change of representative identifies the translates. -/
theorem mk_acts_of_mk_eq {x x' : WidePoints P.H} {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) (g : AdelicGroupPoints F Y.B) :
    (Quotient.mk _ (Y.acts x' g) : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x (h * g)) := by
  rw [← Y.acts_acts]
  apply Quotient.sound
  have hm := QuotientGroup.rightRel_apply.mp (Quotient.exact hx.symm)
  refine QuotientGroup.rightRel_apply.mpr ?_
  simp only [acts] at hm ⊢
  have e : x * Y.wide (extend Y.B h) * Y.wide (extend Y.B g) * (x' * Y.wide (extend Y.B g))⁻¹ =
      (x' * (x * Y.wide (extend Y.B h))⁻¹)⁻¹ := by
    group
  rw [e]
  exact (wideMap P.i).range.inv_mem hm

/-- A representative of a translate of `x'` gives `x'` as a translate of `x`. -/
theorem mk_eq_acts_of_mk_acts_eq {x x' : WidePoints P.H} {g g' : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ (Y.acts x' g') : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x g)) :
    (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x (g * g'⁻¹)) := by
  have := Y.mk_acts_of_mk_eq hx g'⁻¹
  rwa [Y.acts_acts, mul_inv_cancel, Y.acts_one] at this

/-- The relation between two representatives is symmetric. -/
theorem mk_eq_acts_inv {x x' : WidePoints P.H} {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) :
    (Quotient.mk _ x : LeftQuotient (wideMap P.i).range) = Quotient.mk _ (Y.acts x' h⁻¹) := by
  have := Y.mk_acts_of_mk_eq hx h⁻¹
  rw [mul_inv_cancel, Y.acts_one] at this
  exact this.symm

/-- Left translation by `h` from the orbit at `x'` to the orbit at `x`, when `x'` lies in
the coset of `x ψ₁(h)`. -/
def orbitShift {x x' : WidePoints P.H} {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) : Y.Orbit x' → Y.Orbit x :=
  Quotient.lift (fun g => Y.orbitMap x (h * g)) (fun g g' hgg' => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have := (Y.mem_stabilizer_of_mk_eq hx _).mp (QuotientGroup.rightRel_apply.mp hgg')
    convert this using 1
    group)

/-- The change of representative on classes. -/
theorem orbitShift_orbitMap {x x' : WidePoints P.H} {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) (g : AdelicGroupPoints F Y.B) :
    Y.orbitShift hx (Y.orbitMap x' g) = Y.orbitMap x (h * g) :=
  rfl

variable {Y} in
/-- The change of representative is compatible with the orbit maps into the special
space. -/
theorem orbitSpace_orbitShift
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x x' : WidePoints P.H} (hx₀ : P.Admissible D x) (hx₁ : P.Admissible D x')
    {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) (a : Y.Orbit x') :
    Y.orbitSpace hD hx₀ (Y.orbitShift hx a) = Y.orbitSpace hD hx₁ a := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  exact Subtype.ext (Y.mk_acts_of_mk_eq hx g).symm

variable {Y} in
/-- Orbits through a common point of the special space have the same image. -/
theorem range_orbitSpace_eq
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x x' : WidePoints P.H} (hx₀ : P.Admissible D x) (hx₁ : P.Admissible D x')
    {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) :
    Set.range (Y.orbitSpace hD hx₁) = Set.range (Y.orbitSpace hD hx₀) := by
  have hx' := Y.mk_eq_acts_inv hx
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    exact ⟨Y.orbitShift hx a, orbitSpace_orbitShift hD hx₀ hx₁ hx a⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨Y.orbitShift hx' a, orbitSpace_orbitShift hD hx₁ hx₀ hx' a⟩

variable {Y} in
/-- Two orbits in the special space are equal or disjoint. -/
theorem range_orbitSpace_eq_of_mem
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x x' : WidePoints P.H} (hx₀ : P.Admissible D x) (hx₁ : P.Admissible D x')
    {a : P.Space D} (ha₀ : a ∈ Set.range (Y.orbitSpace hD hx₀))
    (ha₁ : a ∈ Set.range (Y.orbitSpace hD hx₁)) :
    Set.range (Y.orbitSpace hD hx₁) = Set.range (Y.orbitSpace hD hx₀) := by
  obtain ⟨b, rfl⟩ := ha₀
  obtain ⟨b', hb'⟩ := ha₁
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  obtain ⟨g', rfl⟩ := Quotient.exists_rep b'
  exact range_orbitSpace_eq hD hx₀ hx₁
    (Y.mk_eq_acts_of_mk_acts_eq (congrArg Subtype.val hb'))

/-- A point of the special space lies on the orbit of each of its representatives. -/
theorem mem_range_orbitSpace_self
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {a : P.Space D} {x : WidePoints P.H} (hx : P.Admissible D x)
    (ha : (Quotient.mk _ x : LeftQuotient (wideMap P.i).range) = a.val) :
    a ∈ Set.range (Y.orbitSpace hD hx) :=
  ⟨Y.orbitMap x 1, Subtype.ext (by rw [orbitSpace_orbitMap, acts_one, ha])⟩

section Topology

/-- The change of representative is continuous. -/
theorem continuous_orbitShift [IsAffine Y.B.X.left] {x x' : WidePoints P.H}
    {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) : Continuous (Y.orbitShift hx) :=
  Continuous.quotient_lift (continuous_quotient_mk'.comp (continuous_const.mul continuous_id)) _

/-- The change of representative as a homeomorphism of orbits. -/
def orbitHomeomorph [IsAffine Y.B.X.left] {x x' : WidePoints P.H}
    {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (Y.acts x h)) : Y.Orbit x' ≃ₜ Y.Orbit x where
  toFun := Y.orbitShift hx
  invFun := Y.orbitShift (Y.mk_eq_acts_inv hx)
  left_inv a := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep a
    exact congrArg (Y.orbitMap x') (inv_mul_cancel_left h g)
  right_inv a := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep a
    exact congrArg (Y.orbitMap x) (mul_inv_cancel_left h g)
  continuous_toFun := Y.continuous_orbitShift hx
  continuous_invFun := Y.continuous_orbitShift (Y.mk_eq_acts_inv hx)

/-- The topology on the special space generated by the orbit maps. -/
@[instance_reducible]
def orbitTopology
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val) :
    TopologicalSpace (P.Space D) :=
  ⨆ x : {x : WidePoints P.H // P.Admissible D x},
    TopologicalSpace.coinduced (Y.orbitSpace hD x.2) inferInstance

/-- A set is open for the orbit topology when its preimage under every orbit map is open. -/
theorem isOpen_orbitTopology_iff
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    (U : Set (P.Space D)) :
    IsOpen[Y.orbitTopology hD] U ↔
      ∀ (x : WidePoints P.H) (hx : P.Admissible D x), IsOpen (Y.orbitSpace hD hx ⁻¹' U) := by
  rw [orbitTopology, isOpen_iSup_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.1 x.2⟩

/-- Each orbit map is an open embedding for the orbit topology. -/
theorem isOpenEmbedding_orbitSpace [IsAffine Y.B.X.left]
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x : WidePoints P.H} (hx : P.Admissible D x) :
    @IsOpenEmbedding _ _ _ (Y.orbitTopology hD) (Y.orbitSpace hD hx) := by
  let := Y.orbitTopology hD
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (Y.orbitSpace_injective hD hx) ?_
  · exact continuous_iff_coinduced_le.mpr (le_iSup_of_le (⟨x, hx⟩ : {x // P.Admissible D x}) le_rfl)
  · intro V hV
    refine (Y.isOpen_orbitTopology_iff hD _).mpr fun x' hx' => ?_
    by_cases hc : ∃ h, (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) =
        Quotient.mk _ (Y.acts x h)
    · obtain ⟨h, hh⟩ := hc
      have : Y.orbitSpace hD hx' ⁻¹' (Y.orbitSpace hD hx '' V) = Y.orbitShift hh ⁻¹' V := by
        ext b
        simp only [Set.mem_preimage, Set.mem_image]
        rw [← orbitSpace_orbitShift hD hx hx' hh b]
        exact ⟨fun ⟨c, hc, he⟩ => Y.orbitSpace_injective hD hx he ▸ hc, fun hb => ⟨_, hb, rfl⟩⟩
      rw [this]
      exact hV.preimage (Y.continuous_orbitShift hh)
    · convert isOpen_empty
      ext b
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨c, -, hcb⟩
      obtain ⟨g, rfl⟩ := Quotient.exists_rep b
      obtain ⟨g', rfl⟩ := Quotient.exists_rep c
      exact hc ⟨_, Y.mk_eq_acts_of_mk_acts_eq (congrArg Subtype.val hcb).symm⟩

/-- A map on an orbit with the values of the orbit map is the orbit map. -/
theorem eq_orbitSpace
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {x : WidePoints P.H} (hx : P.Admissible D x) (e : Y.Orbit x → P.Space D)
    (he : ∀ g, (e (Y.orbitMap x g)).val = Quotient.mk _ (Y.acts x g)) :
    e = Y.orbitSpace hD hx := by
  funext a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  exact Subtype.ext (he g)

/-- A topology on the special space for which every orbit map is an open embedding is the
orbit topology. -/
theorem eq_orbitTopology
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    (t : TopologicalSpace (P.Space D))
    (ht : ∀ (x : WidePoints P.H) (hx : P.Admissible D x),
      @IsOpenEmbedding _ _ _ t (Y.orbitSpace hD hx)) :
    t = Y.orbitTopology hD := by
  refine TopologicalSpace.ext_iff.mpr fun U => ?_
  rw [isOpen_orbitTopology_iff]
  let := t
  constructor
  · intro hU x hx
    exact (ht x hx).continuous.isOpen_preimage U hU
  · intro h
    have hU : U = ⋃ x : {x : WidePoints P.H // P.Admissible D x},
        Y.orbitSpace hD x.2 '' (Y.orbitSpace hD x.2 ⁻¹' U) := by
      ext a
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      constructor
      · intro ha
        obtain ⟨x, hxa⟩ := Quotient.exists_rep a.val
        have hx := a.property x hxa
        obtain ⟨b, hb⟩ := Y.mem_range_orbitSpace_self hD hx hxa
        exact ⟨⟨x, hx⟩, b, hb ▸ ha, hb⟩
      · rintro ⟨x, b, hb, rfl⟩
        exact hb
    rw [hU]
    exact isOpen_iUnion fun x => (ht x.1 x.2).isOpenMap _ (h x.1 x.2)

end Topology

/-- The topology of a Tamagawa volume is the orbit topology. -/
theorem topology_eq_of_measures
    (hD : ∀ x : WidePoints P.H, P.Admissible D x ↔ ∃ a : P.Space D, Quotient.mk _ x = a.val)
    {dx : P.Volume D} (h : Y.Measures dx) : dx.topology = Y.orbitTopology hD := by
  obtain ⟨-, db, -, hm⟩ := h
  refine Y.eq_orbitTopology hD dx.topology fun x hx => ?_
  obtain ⟨m, dq, e, -, -, he, hge, -, -⟩ := hm x hx
  rw [Y.eq_orbitSpace hD hx e hge] at he
  exact he

end Enlargement.Inner

end Langlands.Stabilization.TwistedElliptic

import Langlands.Stabilization.TwistedElliptic.RationalFactorTransfer

/-! # From transfer of factors to comparison of rational transporter classes -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option maxHeartbeats 800000 in
theorem rationalClassReduction : RationalClassReductionStatement.{u} := by
  intro hSpace hTr hFac F _ _ G hG θ L D q M p w h T R A B φ hφ P c a z hcorr hz
  obtain ⟨Q, x, hx, C, d, b, hdef, hcyc, rfl⟩ := hz
  obtain ⟨y, hy, C', d', b', hd', hb', K, hmatch⟩ :=
    hFac hG D M p w h T R A B φ hφ P c Q x hx C d b hdef hcyc
  have hq : D.IsSpecialPoint q := by
    obtain ⟨A₀, he, hs, _⟩ := h.2.1
    exact ⟨A₀, he, hs⟩
  obtain ⟨htrans, C₀, hC₀⟩ := (((hSpace hG D P hq).1.2.2 a).2 y ((hcorr y).mpr hy))
  obtain ⟨u, hu⟩ := (hTr D P (P.endpoint D a) y hq ((htrans _).mpr rfl)).2
  obtain ⟨hd, hb, hc⟩ := (hu C').2 d' b' hd' hb'
  have he := ((hu C₀).1 _).mp hC₀
  have hu' := ((hu C').1 (R.tori.classes.classOf ⟨C'.triple d' b', hc⟩)).mp
    ⟨d', b', hd, hb, hd', hb', hc, rfl⟩
  exact (hmatch.onH0 (T.tori.projection.cycles ⟨C.triple d b, hcyc⟩).property hc).trans
    (hu'.trans he.symm)

end Langlands.Stabilization.TwistedElliptic

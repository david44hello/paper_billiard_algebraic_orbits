-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetActual
public import Billiards.JetConvolve
public import Billiards.JetPointwise
@[expose] public section

noncomputable section
namespace Billiards.Jet
open Finset

open Filter Topology Chords

namespace Generic
variable {I J : ParamInterval} (G : Generic I J)

abbrev K := FractionRing G.Ambient
def includeValue : G.Ambient →+* G.K := algebraMap G.Ambient G.K
def read : (Params → ℂ) →+* G.K := G.includeValue.comp G.value

def embed : G.F →+* G.K :=
  IsFractionRing.lift (g := G.includeValue.comp G.ring.subtype)
    ((IsFractionRing.injective G.Ambient G.K).comp Subtype.val_injective)

instance charK : CharZero G.K := charZero_of_injective_ringHom G.embed.injective

theorem read_eq (f g : Params → ℂ) :
    G.read f = G.read g ↔ f =ᶠ[G.U.toFilter] g := by
  change G.includeValue (G.value f) = G.includeValue (G.value g) ↔ _
  exact (IsFractionRing.injective G.Ambient G.K).eq_iff.trans Germ.coe_eq

theorem read_coeff (f : Params → ℂ) (hf : AnalyticOnNhd ℝ f (rectangle I J)) :
    G.embed (G.coeff f hf) = G.read f := by
  exact IsFractionRing.lift_algebraMap (K := G.F) (g := G.includeValue.comp G.ring.subtype)
    ((IsFractionRing.injective G.Ambient G.K).comp Subtype.val_injective) (G.of f hf)

theorem read_len (A : ArcPair I J) :
    G.embed (G.length A).l = G.read (fun z => (A.D z : ℂ)) :=
  G.read_coeff _ (fun z hz => (Complex.ofRealCLM.analyticAt _).comp (f := A.D) (A.analytic_D z hz))

theorem read_grid (A : ArcPair I J) (k : Grid 5 22) :
    G.embed ((G.length A).grid k) = G.read (fun z => A.ab 5 22 z k) := by
  obtain ⟨h,he⟩ := G.grid_at A k
  rw [he,read_coeff]

/-- One scalar extension can contain all coefficients of a family
of competing jets with no analytic dependence whatsoever. -/
def series (T : Params → ℕ → ℕ → ℂ) (i : ℕ) : PowerSeries G.K :=
  PowerSeries.mk (fun n => G.read (fun z => T z i n))

theorem read_series (T : Params → ℕ → ℕ → ℂ) (i n : ℕ) :
    PowerSeries.coeff n (G.series T i) = G.read (fun z => T z i n) :=
  PowerSeries.coeff_mk _ _

theorem pure_series (T : Params → ℕ → ℕ → ℂ)
    (hz : ∀ z i n, 0 < i → 0 < n → T z i n = 0)
    (i : ℕ) (hi : 0 < i) : G.series T i = PowerSeries.C (G.read (fun z => T z i 0)) := by
  ext n
  rw [read_series,PowerSeries.coeff_C]
  split_ifs with he
  · rw [he]
  have h : (fun z => T z i n) = 0 := funext (fun z => hz z i n hi (Nat.pos_of_ne_zero he))
  rw [h,map_zero]

theorem product_series (T V : Params → ℕ → ℕ → ℂ) (m n : ℕ) :
    PowerSeries.coeff n (coefficients (G.series T) (G.series V) m) =
      G.read (fun z => ∑ i ∈ range (m+1), ∑ k ∈ range (n+1), T z i k * V z (m-i) (n-k)) := by
  rw [coefficients,JetConvolve.coeff_conv]
  let h (z) (i k : ℕ) := T z i k * V z (m-i) (n-k)
  have hh : G.value (fun z => ∑ i ∈ range (m+1), ∑ k ∈ range (n+1), T z i k * V z (m-i) (n-k)) =
      ∑ i ∈ range (m+1), ∑ k ∈ range (n+1),
        G.value (fun z => T z i k) * G.value (fun z => V z (m-i) (n-k)) :=
    JetPointwise.map_sum G.U m n h
  simp only [read_series,read,RingHom.comp_apply,hh,map_sum,map_mul]

end Generic

end Billiards.Jet

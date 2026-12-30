-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetPointwise

open Filter
theorem map_sum {X : Type} (U : Ultrafilter X) (m n : ℕ)
    (f : X → ℕ → ℕ → ℂ) :
    (↑(fun x => ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1), f x i j) : Germ U.toFilter ℂ) =
    ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
       (↑(fun x => f x i j) : Germ U.toFilter ℂ) := by
  let φ : (X → ℂ) →+* Germ U.toFilter ℂ := by
    apply Germ.coeRingHom
  have h :
      (fun x => ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1), f x i j) =
      ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
        (fun x => f x i j) := by
    funext x
    simp only [Finset.sum_apply]
  change φ (fun x => ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1), f x i j) =
    ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
      φ (fun x => f x i j)
  rw [h]
  simp only [_root_.map_sum]

end Billiards.JetPointwise

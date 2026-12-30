-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Billiards.JetImports
@[expose] public section

noncomputable section
namespace Billiards.JetBadPoint

open Filter Set Topology

private theorem dense_inter {X : Type} [TopologicalSpace X]
    {I U V : Set X} (hU : IsOpen U) (hUI : U ⊆ I)
    (hUd : I ⊆ closure U) (hVd : I ⊆ closure V) :
    I ⊆ closure (U ∩ V) := by
  intro x hx
  rw [mem_closure_iff]
  intro W hW hxW
  obtain ⟨y, hyW, hyU⟩ :=
    mem_closure_iff.mp (hUd hx) W hW hxW
  obtain ⟨z, ⟨hzW, hzU⟩, hzV⟩ :=
    mem_closure_iff.mp (hVd (hUI hyU)) (W ∩ U) (hW.inter hU) ⟨hyW, hyU⟩
  exact ⟨z, hzW, hzU, hzV⟩

/-- If a conclusion fails to hold on any relatively open dense subset
of a nonempty open set, there is an ultrafilter concentrating on bad
points and on every dense open test set. -/
theorem failure {X : Type} [TopologicalSpace X] (I : Set X) (hI : IsOpen I)
    (p : X → Prop)
    (hp : ¬ ∃ U : Set X, IsOpen U ∧ U ⊆ I ∧ I ⊆ closure U ∧ ∀ x ∈ U, p x) :
    ∃ F : Ultrafilter X, (∀ᶠ x in F.toFilter, x ∈ I ∧ ¬ p x) ∧
      ∀ U : Set X, IsOpen U → U ⊆ I → I ⊆ closure U →
        ∀ᶠ x in F.toFilter, x ∈ U := by
  classical
  let f : Filter X :=
    { sets := {s | ∃ U : Set X, IsOpen U ∧ U ⊆ I ∧ I ⊆ closure U ∧
                    ∀ x ∈ U, ¬ p x → x ∈ s}
      univ_sets := by
        exact ⟨I, hI, fun _ hx => hx, subset_closure,
          fun x _ _ => Set.mem_univ x⟩
      sets_of_superset := by
        intro s t hs hst
        obtain ⟨U, hU, hUI, hUd, hUs⟩ := hs
        exact ⟨U, hU, hUI, hUd, fun x hx hpx => hst (hUs x hx hpx)⟩
      inter_sets := by
        intro s t hs ht
        obtain ⟨U, hU, hUI, hUd, hUs⟩ := hs
        obtain ⟨V, hV, hVI, hVd, hVt⟩ := ht
        refine ⟨U ∩ V, hU.inter hV, fun _ hx => hUI hx.1,
          dense_inter hU hUI hUd hVd, ?_⟩
        intro x hx hpx
        exact ⟨hUs x hx.1 hpx, hVt x hx.2 hpx⟩ }
  haveI : Filter.NeBot f := by
    refine ⟨fun heq => ?_⟩
    have hempty : (∅ : Set X) ∈ f := by
      rw [heq]
      simp
    obtain ⟨U, hU, hUI, hUd, hbad⟩ := hempty
    apply hp
    refine ⟨U, hU, hUI, hUd, ?_⟩
    intro x hx
    by_contra hpx
    exact hbad x hx hpx
  obtain ⟨F, hF⟩ := Ultrafilter.exists_le f
  have hle : F.toFilter ≤ f := hF
  refine ⟨F, ?_, ?_⟩
  · have hbad : {x | x ∈ I ∧ ¬ p x} ∈ f := by
      exact ⟨I, hI, fun _ hx => hx, subset_closure,
        fun _ hx hpx => ⟨hx, hpx⟩⟩
    exact hle hbad
  · intro U hU hUI hUd
    have hmem : U ∈ f := by
      exact ⟨U, hU, hUI, hUd, fun _ hx _ => hx⟩
    exact hle hmem

end Billiards.JetBadPoint

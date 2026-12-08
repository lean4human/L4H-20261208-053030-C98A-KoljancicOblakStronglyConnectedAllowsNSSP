-- trureturing-ref: 6a75e45ffa17e072af804ba14016546336421869
import Target
import D5.S3.Combinatorics.SpectralGraph.KoljancicOblakMinimumArcs

open D5.S3.Combinatorics.SpectralGraph.KoljancicOblakMinimumArcs

private theorem connectedSupportOfStronglyConnected {n : ℕ}
    {arcs : Finset (Fin n × Fin n)} (h : KoljancicOblakAllows.StronglyConnected arcs) :
    ConnectedSupport arcs := by
  intro p hp i j
  induction h i j with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (hp ⟨_, edge⟩)

private theorem endpointStronglyConnected (n : ℕ) (hn : 1 ≤ n) :
    KoljancicOblakAllows.StronglyConnected (endpointSupport n) := by
  let z : Fin n := ⟨0, hn⟩
  let edge (i j : Fin n) := (i, j) ∈ endpointSupport n
  have path (k : ℕ) (hk : k < n) :
      Relation.ReflTransGen edge z ⟨k, hk⟩ ∧ Relation.ReflTransGen edge ⟨k, hk⟩ z := by
    induction k with
    | zero => exact ⟨.refl, .refl⟩
    | succ k ih =>
      have hkn : k < n := by omega
      obtain ⟨forward, backward⟩ := ih hkn
      refine ⟨forward.tail ?_, backward.head ?_⟩ <;> simp [edge, endpointSupport]
  intro i j
  exact (path i.val i.isLt).2.trans (path j.val j.isLt).1

-- The arc enumeration adapts the endpoint_card proof in the pinned TrureTuring module.
-- Copyright 2026 The Omega Institute. Licensed under Apache-2.0.
private theorem endpointCardUpper (n : ℕ) (hn : 1 ≤ n) :
    (endpointSupport n).card ≤ 2 * n - 1 := by
  let z : Fin n := ⟨0, hn⟩
  -- The loop and the two orientations of each consecutive pair cover the support.
  let arc : Unit ⊕ (Fin (n - 1) ⊕ Fin (n - 1)) → endpointSupport n
    | .inl _ => ⟨(z, z), by simp [endpointSupport, z]⟩
    | .inr (.inl i) => ⟨(⟨i.val, by have := i.isLt; omega⟩,
        ⟨i.val + 1, by have := i.isLt; omega⟩), by simp [endpointSupport]⟩
    | .inr (.inr i) => ⟨(⟨i.val + 1, by have := i.isLt; omega⟩,
        ⟨i.val, by have := i.isLt; omega⟩), by simp [endpointSupport]⟩
  have covers : Function.Surjective arc := by
    rintro ⟨⟨i, j⟩, hij⟩
    simp only [endpointSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    rcases hij with ⟨hi, hj⟩ | hForward | hBackward
    · refine ⟨.inl (), Subtype.ext (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))⟩
    · let k : Fin (n - 1) := ⟨i.val, by have := j.isLt; omega⟩
      exact ⟨.inr (.inl k), Subtype.ext (Prod.ext rfl (Fin.ext hForward))⟩
    · let k : Fin (n - 1) := ⟨j.val, by have := i.isLt; omega⟩
      exact ⟨.inr (.inr k), Subtype.ext (Prod.ext (Fin.ext hBackward) rfl)⟩
  have count := Fintype.card_le_of_surjective arc covers
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_coe] at count
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have lower (arcs : Finset (Fin n × Fin n))
      (hconn : KoljancicOblakAllows.StronglyConnected arcs)
      (hallow : KoljancicOblakAllows.AllowsNSSP arcs) : 2 * n - 1 ≤ arcs.card := by
    obtain ⟨A, hA, hN⟩ := hallow
    exact nssp_arc_bound_of_connected hn arcs (connectedSupportOfStronglyConnected hconn) A hA hN
  refine ⟨lower, ?_⟩
  let E := endpointSupport n
  have hconn : KoljancicOblakAllows.StronglyConnected E := endpointStronglyConnected n hn
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => if (i, j) ∈ E then 1 else 0
  have hA : ExactSupport E A := by
    intro i j
    by_cases h : (i, j) ∈ E <;> simp [A, h]
  have hallow : KoljancicOblakAllows.AllowsNSSP E :=
    ⟨A, hA, endpoint_requires n hn A hA⟩
  exact ⟨E, hconn, hallow, le_antisymm (endpointCardUpper n hn) (lower E hconn hallow)⟩

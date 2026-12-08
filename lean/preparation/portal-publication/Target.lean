import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation

/-- A directed path, possibly empty, joins every ordered pair of vertices. -/
def KoljancicOblakAllows.StronglyConnected {n : ℕ} (arcs : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun u v => (u, v) ∈ arcs) i j

/-- The nonzero entries of the real matrix are precisely the arcs. -/
def KoljancicOblakAllows.ExactSupport {n : ℕ} (arcs : Finset (Fin n × Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j ≠ 0 ↔ (i, j) ∈ arcs

/-- The nonsymmetric strong spectral property. -/
def KoljancicOblakAllows.HasNSSP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, A i j * X i j = 0) →
    A * X.transpose - X.transpose * A = 0 → X = 0

/-- Some real realization with exactly this support has the nSSP. -/
def KoljancicOblakAllows.AllowsNSSP {n : ℕ} (arcs : Finset (Fin n × Fin n)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, ExactSupport arcs A ∧ HasNSSP A

/-- Problem 2.9, second question, of arXiv:2604.21552v1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ arcs : Finset (Fin n × Fin n),
      KoljancicOblakAllows.StronglyConnected arcs →
      KoljancicOblakAllows.AllowsNSSP arcs → 2 * n - 1 ≤ arcs.card) ∧
    (∃ arcs : Finset (Fin n × Fin n),
      KoljancicOblakAllows.StronglyConnected arcs ∧
      KoljancicOblakAllows.AllowsNSSP arcs ∧ arcs.card = 2 * n - 1)

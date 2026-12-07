import Mathlib

namespace HypercubeRouting

def Vertex (d : Nat) := Fin d → Bool

/-- The number of coordinates at which two vertices differ. -/
def hammingDistance {d : Nat} (u v : Vertex d) : Nat := by
  unfold Vertex at u v
  exact (Finset.univ.filter (fun i : Fin d => u i ≠ v i)).card

/-- A vertex differs from itself at no coordinates. -/
@[simp] theorem hammingDistance_self {d : Nat} (u : Vertex d) :
    hammingDistance u u = 0 := by
  simp [hammingDistance]

/-- Swapping the vertices does not change their Hamming distance. -/
theorem hammingDistance_comm {d : Nat} (u v : Vertex d) :
    hammingDistance u v = hammingDistance v u := by
  unfold hammingDistance
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

/-- Hamming distance is zero exactly when the vertices are equal. -/
@[simp] theorem hammingDistance_eq_zero_iff {d : Nat} (u v : Vertex d) :
    hammingDistance u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hcoords : ∀ i : Fin d, u i = v i := by
      simpa [hammingDistance, Finset.card_eq_zero] using h
    funext i
    exact hcoords i
  · intro h
    subst v
    exact hammingDistance_self u

/-- At most all of the coordinates can differ. -/
theorem hammingDistance_le_dimension {d : Nat} (u v : Vertex d) :
    hammingDistance u v ≤ d := by
  unfold Vertex at u v
  unfold hammingDistance
  calc
    (Finset.univ.filter (fun i : Fin d => u i ≠ v i)).card
        ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = d := by simp

/-- Two vertices are adjacent when they differ at exactly one coordinate. -/
def Adjacent {d : Nat} (u v : Vertex d) : Prop :=
  hammingDistance u v = 1

/-- Adjacency is symmetric because Hamming distance is symmetric. -/
theorem adjacent_symm {d : Nat} {u v : Vertex d} (h : Adjacent u v) :
    Adjacent v u := by
  unfold Adjacent at h ⊢
  rw [hammingDistance_comm v u]
  exact h

/-- No vertex is adjacent to itself. -/
@[simp] theorem not_adjacent_self {d : Nat} (u : Vertex d) :
    ¬ Adjacent u u := by
  simp [Adjacent]

/-- The d-dimensional hypercube, with edges between vertices differing in one bit. -/
def hypercube (d : Nat) : SimpleGraph (Vertex d) where
  Adj := Adjacent
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := ⟨fun u => not_adjacent_self u⟩

/-- Graph adjacency is exactly the Hamming-distance-one condition. -/
@[simp] theorem hypercube_adj_iff {d : Nat} (u v : Vertex d) :
    (hypercube d).Adj u v ↔ hammingDistance u v = 1 := by
  rfl

end HypercubeRouting

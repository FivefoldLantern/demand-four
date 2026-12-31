import Engine

namespace DemandFour.Poly

def passed (m : Matrix) (s : State) := ∃ u, run m u s = true

theorem branch {m : Matrix} {s : State} (i : Nat)
    (hi : i < m.n ∧ s.free / B^i % B = 1)
    (yes : passed m (takeYes m s i)) (no : passed m (takeNo m s i)) :
    passed m s := by
  obtain ⟨l,hl⟩ := yes
  obtain ⟨r,hr⟩ := no
  exact ⟨.fork i l r, by simp [run,hi.1,hi.2,hl,hr]⟩
end DemandFour.Poly

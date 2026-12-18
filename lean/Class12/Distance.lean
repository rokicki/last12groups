import Class12.Potentials

/-!
All the finite checks, including the large ones, run in the Lean kernel.
At a vertex, k is the positive corner following the crossing from
positive corner i to negative corner j. The variable u tracks the
change of the terminal edge index, divided by 4, modulo 6.
-/
namespace Class12

set_option maxHeartbeats 8000000

theorem first_pair : ∀ (m : Bool) (r j k : Tag),
    12 ≤ across m r j + along m j k + posDist m r k (delta m 0 r j) := by
  decide +kernel

theorem terminal_crossing : ∀ (m : Bool) (r i j : Tag) (u : Res),
    posDist m r i u ≤ across m i j + negDist m r j (delta m u i j) := by
  decide +kernel

theorem initial_crossing : ∀ (m : Bool) (r j k : Tag) (u : Res),
    negDist m r j u ≤ along m j k + posDist m r k u := by
  decide +kernel

theorem finish_crossing : ∀ (m : Bool) (r j : Tag),
    negDist m r j 0 ≤ along m j r := by
  decide +kernel

end Class12

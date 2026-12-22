module
public import Reach.MergeIntervals

@[expose] public section

/-! An operation affects only intervals containing a home loop or the commanded ordered pair. -/
namespace Reach.Snapshot
open Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

def route (o : Op n) : List (Key n) := [(o.a,o.a),(o.b,o.b),commandPair o]

def needed (o : Op n) (K : List (Key n)) := ∃ e ∈ route o, e ∈ K

theorem untouched_raw (h : ¬needed o K) :
    remains (raw K) (o::H) = remains (raw K) H := by
  funext x y; apply propext
  simp only [remains,denies_next]
  have k : raw K x y → (x,y) ≠ commandPair o :=
    fun t e => h ⟨(x,y),by simp [route,e],t⟩
  grind

theorem away_home (s : sequence G (L++K++U)) (a : incident K x) (m : (x,x) ∉ K) :
    rimOf L K U x := by
  have k := s.loop x
  simp only [List.mem_append,m,or_false] at k
  exact ⟨a,(x,x),List.mem_append.mpr k,.inl rfl⟩

theorem untouched_terminals (s : sequence G (L++K++U)) (h : ¬needed o K)
    (a : incident K x) : terminals (o::H) L K U x ↔ terminals H L K U x := by
  constructor
  · rintro (t|t)
    · exact .inl t
    rcases named_next.mp t with (rfl|rfl)|g
    · exact .inl (away_home s a (fun u => h ⟨_,by simp [route],u⟩))
    · exact .inl (away_home s a (fun u => h ⟨_,by simp [route],u⟩))
    exact .inr g
  rintro (t|t)
  · exact .inl t
  exact .inr (named_next.mpr (.inr t))

theorem off_path (s : sequence G (L++K++U)) (h : ¬needed o K) :
    summary (o::H) L K U = summary H L K U := by
  unfold summary
  rw [untouched_raw h]
  exact shrink_signature (A:=mux (terminals (o::H) L K U) (terminals H L K U))
    (remains_closed _ _) (fun _ a => untouched_terminals s h a)

theorem needed_sub (h : needed o K) (l : K ⊆ L) : needed o L :=
  let ⟨e,t,u⟩ := h
  ⟨e,t,l u⟩

theorem route_root (s : sequence G L) (o : Op n) : needed o L :=
  ⟨_,by simp [route],s.loop o.a⟩

theorem rim_bound (s : sequence G (L++K++U)) : size (rimOf L K U) ≤ 2 * width n :=
  s.2.interval

def capacity (n : Nat) := 2 * width n + radius n * 2

theorem terminal_bound (s : sequence G (L++K++U)) (b : H.length ≤ radius n) :
    size (terminals H L K U) ≤ capacity n := by
  exact Nat.le_trans (merge_bound _ _)
    (Nat.add_le_add (rim_bound s) (Nat.le_trans (named_cap _) (Nat.mul_le_mul_right 2 b)))

theorem labels_at (a : planar G) (s : sequence G (L++K++U)) (H : List (Op n)) :
    ∃ l, Labeled (remains (raw K) H) (terminals H L K U) (logScale n) l := by
  apply planar_labels
  · apply base_sub a
    intro x y h
    exact (s.1.2 _).mp (List.mem_append_left _ (List.mem_append_right _ h.1))
  apply Nat.lt_of_le_of_lt (ceiling _)
  exact Nat.lt_of_le_of_lt (show n ≤ n+2 by omega) Nat.lt_log2_self

end Reach.Snapshot

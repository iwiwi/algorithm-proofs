module
public import Two.Frontier.ScaleTime

@[expose] public section
namespace Two
open Keys

/-- Union over (i,j]. -/
def stockpile (i : Nat) (f : Nat → Keys) : Nat → Keys
  | 0 => empty
  | j+1 => if i ≤ j then (stockpile i f j).union (f (j+1)) else empty

variable {i j t : Nat} {f : Nat → Keys} {x P : Int}

theorem mem_stockpile : x ∈ stockpile i f j ↔ ∃ u, i < u ∧ u ≤ j ∧ x ∈ f u := by
  induction j with
  | zero => simp [stockpile]; omega
  | succ j ih =>
    rw [stockpile]
    split
    · rw [mem_union,ih]
      constructor
      · rintro (⟨u,h,v,m⟩|h)
        · exact ⟨u,h,by omega,m⟩
        exact ⟨_,by omega,Nat.le_refl _,h⟩
      · rintro ⟨u,h,v,m⟩
        by_cases k : u=j+1
        · exact .inr (k ▸ m)
        exact .inl ⟨u,h,by omega,m⟩
    · simp; omega

theorem stockpileSize (i j : Nat) (f : Nat → Keys) :
    (stockpile i f j).size ≤ portion i (fun u => (f u).size) j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [stockpile,portion]
    split
    · exact Nat.le_trans (card_union ..) (Nat.add_le_add_right ih _)
    · exact Nat.le_refl _

theorem stockpileInside (h : ∀ u, i < u → u ≤ j → Inside P (f u)) :
    Inside P (stockpile i f j) := by
  intro x m
  obtain ⟨u,l,r,p⟩ := mem_stockpile.mp m
  exact h _ l r _ p

namespace Relay

/-- Each retained temporal view gets its own erasure triggers, together with
the new triggers of its strictly younger neighbors. -/
structure Signals where
  count : Nat
  drop : Nat → Keys
  old : Nat → Keys
  now : Nat → Keys
  fresh : Keys

def Signals.issue (q : Signals) (i : Nat) :=
  (q.drop (i-1)).union ((q.now i).diff (q.old i))
def Signals.gather (q : Signals) (i : Nat) :=
  (stockpile i q.issue q.count).union
    ((q.drop q.count).union ((q.now (q.count+1)).union q.fresh))
def Signals.applyTo (q : Signals) (i : Nat) (a : Keys) :=
  a.union (q.gather i)

variable {q : Signals} {a b : Keys}

theorem self (q : Signals) (_e : 1 ≤ i) (t : i ≤ q.count)
    (h : x ∈ q.drop i) : x ∈ q.gather i := by
  by_cases m : i=q.count
  · rw [Signals.gather]; subst i; simp [h]
  exact (mem_union ..).mpr (.inl (mem_stockpile.mpr
    ⟨i+1,by omega,by omega,(mem_union ..).mpr (.inl h)⟩))

theorem pass (q : Signals) (i : Nat) (h : x ∈ q.gather (i+1)) :
    x ∈ q.gather i := by
  rcases (mem_union ..).mp h with c|c
  · obtain ⟨u,l,r,e⟩ := mem_stockpile.mp c
    exact (mem_union ..).mpr (.inl (mem_stockpile.mpr ⟨u,by omega,r,e⟩))
  exact (mem_union ..).mpr (.inr c)

theorem act (q : Signals) (i : Nat) (_e : i < q.count)
    (old : ∀ x ∈ b, x ∈ a) (h : x ∈ q.applyTo (i+1) b) :
    x ∈ q.applyTo i a :=
  (mem_union ..).mpr (((mem_union ..).mp h).imp (old _) (pass _ _))

theorem opening (q : Signals) (e : i < q.count)
    (old : ∀ x ∈ q.old (i+1), x ∈ a) (h : x ∈ q.now (i+1)) :
    x ∈ q.applyTo i a := by
  by_cases u : x ∈ q.old (i+1)
  · exact (mem_union ..).mpr (.inl (old _ u))
  exact (mem_union ..).mpr (.inr ((mem_union ..).mpr (.inl
    (mem_stockpile.mpr ⟨i+1,by omega,e,(mem_union ..).mpr
      (.inr ((mem_diff ..).mpr ⟨h,u⟩))⟩))))

theorem atEnd (q : Signals) (a : Keys) (h : x ∈ q.now (q.count+1) ∨ x ∈ q.fresh) :
    x ∈ q.applyTo q.count a :=
  (mem_union ..).mpr (.inr ((mem_union ..).mpr (.inr
    ((mem_union ..).mpr (.inr ((mem_union ..).mpr h))))))

theorem inside (q : Signals)
    (r : ∀ j, 1 ≤ j → j ≤ q.count → Inside P (q.drop j))
    (w : ∀ j, 1 ≤ j → j ≤ q.count+1 → Inside P (q.now j))
    (u : Inside P q.fresh) (e : 1 ≤ i) (t : i ≤ q.count) :
    Inside P (q.gather i) := by
  refine Inside.union (stockpileInside ?_) ((r _ (by omega) (Nat.le_refl _)).union
    ((w _ (by omega) (by omega)).union u))
  intro j a b
  exact (r (j-1) (by omega) (by omega)).union
    (fun _ h => w j (by omega) (by omega) _ ((mem_diff ..).mp h).1)

end Relay
end Two

module
public import Reach.Linear

@[expose] public section

/-! Two boundary lists. Empty lists model zero and one exposed circle.
The hub and barrier assumptions concern the complete lists. The active
subsequence is computed from the input certificate. -/
namespace Reach.Contours
open Gap Signs Extract Same Publish

structure Frame (V : Type) where
  len : Bool → Nat
  port : Bool → Nat → V
  rank : V → Nat
  side : V → Bool

variable {V : Type} {E H : Net V} {T : PredV V}
    {c : Frame V} {u : Bool} {x y : V} {v : List Nat} {i : Nat}

def on (c : Frame V) (T : PredV V) (u : Bool) : PredV V := fun x => T x ∧ c.side x = u

structure Fitted (c : Frame V) (T : PredV V) : Prop where
  inside : ∀ u i, i < c.len u →
    T (c.port u i) ∧ c.side (c.port u i) = u ∧ c.rank (c.port u i) = i
  back : ∀ x, T x → c.rank x < c.len (c.side x) ∧ c.port (c.side x) (c.rank x) = x

structure Drawn (c : Frame V) (T : PredV V) (E : Net V) : Prop extends Fitted c T where
  ordinary : ∀ u, Facial (plain E) (c.port u) (c.len u)
  sheets : ∀ u, Facial E (fun i => (c.port u i,false)) (c.len u)
  hub : ∀ u, 0 < c.len u → 0 < c.len (!u) → HubFace E (on c T (!u)) (c.port u) (c.len u)
  odd : ∀ u, 0 < c.len u → 0 < c.len (!u) → OddBarrier E (on c T (!u)) (c.port u) (c.len u)

theorem reverse_index (f : Fitted c T) (h : on c T u x) :
    c.rank x < c.len u ∧ c.port u (c.rank x) = x := h.2 ▸ f.back x h.1

def total (c : Frame V) := c.len false + c.len true

theorem each_part (c : Frame V) (a : Bool) : c.len a ≤ total c := by
  cases a <;> unfold total <;> omega

def layout (c : Frame V) (field : V → Bool → Bool → Range) : Layout V :=
  ⟨fun y => c.port (c.side y), c.rank,fun y => c.len (c.side y),
    fun x y => field x (c.side y)⟩

theorem make_layout (g : Drawn c T E) (H : Net V) :
    ∃ field, Valid (layout c field) E H T := by
  have h (x : V) (a b : Bool) :=
    range_exists (hits H (x,false) (c.port a) (c.len a) b)
       (n := c.len a) (fun _ r => r.1)
  let f := fun x a b => Classical.choose (h x a b)
  refine ⟨f,fun y _ i l => (g.inside _ _ l).1,g.back,fun y _ => g.sheets _,?_⟩
  intro x y _ _ b
  exact Classical.choose_spec (h x (c.side y) b)

theorem all_positions (n : Nat) : Ordered n (List.range n) :=
  ⟨fun _ a => List.mem_range.mp a,List.pairwise_lt_range⟩

noncomputable def active (c : Frame V) (T : PredV V) (H : Net V) (u : Bool) :=
  pick (List.range (c.len u))
    (fun i => ∃ x, on c T (!u) x ∧ Path (plain H) x (c.port u i))

theorem chosen (c : Frame V) (T : PredV V) (H : Net V) (u : Bool) :
    Ordered (c.len u) (active c T H u) := (all_positions _).pick _

theorem mem_active (g : Fitted c T) (h : Cert E H T) (u : Bool) (i : Nat) :
    i ∈ active c T H u ↔ i < c.len u ∧ ∃ x, on c T (!u) x ∧
      Path (plain E) x (c.port u i) := by
  rw [active,picked,List.mem_range]
  exact and_congr_right (fun l =>
    exists_congr (fun x => and_congr_right (fun t =>
      (h.proj x _ t.1 (g.inside _ _ l).1).symm)))

theorem facial_restrict {W : Type} {G : Rel W} {p q : Nat → W} {m n : Nat}
    (h : Facial G p n) (j : Nat → Nat) (ok : ∀ i, i < m → j i < n)
    (inc : ∀ a b, a < b → b < m → j a < j b) (ev : ∀ i, i < m → q i = p (j i)) :
    Facial G q m := by
  intro a b c d e u w
  have lt : a < m := by rcases e with k|k <;> omega
  have ls : b < m := by rcases e with k|k <;> omega
  have k : Alt (j a) (j b) (j c) (j d) := by
    rcases e with ⟨s,t,r⟩|⟨s,t,r⟩
    · exact .inl ⟨inc _ _ s ls,inc _ _ t u,inc _ _ r w⟩
    · exact .inr ⟨inc _ _ s lt,inc _ _ t w,inc _ _ r u⟩
  rw [ev _ lt,ev _ ls,ev _ u,ev _ w]
  exact h _ _ _ _ k (ok _ u) (ok _ w)

def jump (n : Nat) (v : List Nat) (i : Nat) :=
  if i < v.length then point v i else n + point v (i-v.length)

theorem jump_lt {n : Nat} (o : Ordered n v) (i : Nat) (h : i < 2*v.length) :
    jump n v i < 2*n := by
  unfold jump
  split
  · rename_i l
    have := o.valid _ (point_mem l)
    omega
  · have := o.valid _ (point_mem (v := v) (i := i-v.length) (by omega))
    omega

theorem jump_inc {n : Nat} (o : Ordered n v) (a b : Nat) (ab : a < b) (bl : b < 2*v.length) :
    jump n v a < jump n v b := by
  unfold jump
  split
  · rename_i am
    split
    · exact o.inc _ _ ab (by assumption)
    · have := o.valid _ (point_mem am)
      omega
  · rename_i am
    rw [ite_eq_right (by omega)]
    exact Nat.add_lt_add_left (o.inc _ _ (by omega) (by omega)) _

theorem subhub {S : PredV V} {p : Nat → V} {n : Nat}
    (o : Ordered n v) (h : HubFace E S p n) :
    HubFace E S (localPos p v) v.length := by
  intro d
  apply facial_restrict (h d) (jump n v) (jump_lt o) (jump_inc o)
  intro i _
  unfold turn jump localPos
  by_cases l : i < v.length
  · simp [l,o.valid _ (point_mem l)]
  · simp [l]

theorem subbarrier {S : PredV V} {p : Nat → V} {n : Nat}
    (o : Ordered n v) (h : OddBarrier E S p n) :
    OddBarrier E S (localPos p v) v.length := by
  intro D z x a b ne f q s ss i l
  exact h D z x a b ne f q s ss (point v i) (o.valid _ (point_mem l))

theorem between (g : Drawn c T E) (h : Cert E H T) (u : Bool) (a : on c T (!u) x)
    (b : i < (active c T H u).length) :
    let z := active c T H u
    let p := localPos (c.port u) z
    Path (plain E) x (p i) ↔ ∃ d, span (hits H (x,false) p z.length d) i := by
  let z := active c T H u
  have o : Ordered (c.len u) z := chosen c T H u
  have k : Active E (on c T (!u)) (localPos (c.port u) z) z.length :=
    fun j m => ((mem_active g.toFitted h u _).mp (point_mem m)).2
  have v := o.valid _ (point_mem b)
  have q : 0 < c.len u := Nat.lt_of_le_of_lt (Nat.zero_le _) v
  have r : 0 < c.len (!u) := Nat.lt_of_le_of_lt (Nat.zero_le _) (reverse_index g.toFitted a).1
  exact cross (p := (x,false)) h a.1 (fun _ l => (g.inside _ _ (o.valid _ (point_mem l))).1)
    k (subhub o (g.hub u q r)) (subbarrier o (g.odd u q r)) b

end Reach.Contours

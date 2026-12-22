module
public import Reach.ClockTour

@[expose] public section

/-! The two events of a return stay inside the closed time window of its stem. This excludes all unrelated leaves, including incoming occurrences from other stems. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {B : State} {H : Wave.Arcs}
namespace Second
variable (t : Second A E B H)
include t

variable {side : Back A E → Bool} {k : Rank} {i j o p l d : Nat}

theorem window (h : stemOf e x) :
    pre B (real x) < pre B (bud e) ∧ pre B (bud e) < post B (real x) := by
  have q := (t.contains e).mpr h.2
  exact ⟨t.forest.before q (diff _ _ _),q.lt⟩

theorem oriented (q : Timed A E B side k) (e : Back A E) : side e = direction k e := by
  obtain ⟨x,m,n,_⟩ := t.g.stem e
  obtain ⟨v,w⟩ := t.window (e:=e) ⟨m,n⟩
  rw [direction,q.enter (e:=e) ⟨m,n⟩,q.tip_pos,insert,first]
  cases b : side e
  · exact (decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt
      (Slots.earlier (o:=B.2+1) (p:=bias B (bud e)) (B:=B) w (Nat.le_refl _))))).symm
  exact (decide_eq_true (Slots.earlier v Slots.bias_cap)).symm

omit t in
theorem local_time (h : between (slot B i o) (slot B j p) (slot B l d))
    (u : o ≤ B.2+1) (v : p ≤ B.2+1) (w : d ≤ B.2+1) :
    (i ≤ l ∧ l ≤ j) ∨ (j ≤ l ∧ l ≤ i) :=
  h.imp (fun e => ⟨Slots.proj (Nat.le_of_lt e.1) w,Slots.proj e.2 v⟩)
    (fun e => ⟨Slots.proj (Nat.le_of_lt e.1) w,Slots.proj e.2 u⟩)

theorem bounds_at (q : Timed A E B side k) (a : stemOf e x)
    (h : between (tip k e) (plug k e) (slot B l d)) (w : d ≤ B.2+1) :
    pre B (real x) ≤ l ∧ l ≤ post B (real x) := by
  rw [q.tip_pos,q.enter a,first,insert] at h
  have u := local_time h (Nat.le_refl _) Slots.bias_cap w
  have v := t.window a
  cases s : side e <;> simp [s,moment] at u <;> omega

theorem nearby (q : Timed A E B side k) (a : stemOf e x)
    (h : between (tip k e) (plug k e) (tip k f) ∨ between (tip k e) (plug k e) (plug k f)) :
    anc A x (tail f) := by
  have m := t.nodes a.1.1
  rcases h with h|h
  · rw [q.tip_pos f,first] at h
    have v := t.bounds_at q a h (Nat.le_refl _)
    exact (t.contains f).mp ((t.forest.moment_iff m (t.bud_live f) true).mp v)
  obtain ⟨y,c,n,_⟩ := t.g.stem f
  rw [q.enter (e:=f) ⟨c,n⟩,insert] at h
  have v := t.bounds_at q a h Slots.bias_cap
  have z := (t.forest.moment_iff m (t.nodes c.1) (side f)).mp v
  exact t.g.trans (t.reflects c.1 z) n

end Second

end Reach.DF

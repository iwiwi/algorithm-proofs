module

public import RangeMode.AgVisit

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Circuit Inputs Wires)
open Thin Probe

theorem Supply.last {p : Circuit} {m : Wires} {w : Rows} (h : Supply p m w) :
    ∀ k ∈ ((p.shape p.depth).gather m.last (p.exec m w p.depth).val (p.n p.depth)).val,
      k<p.U := by
  obtain ⟨x,hx,hw⟩ := h
  have hh := Circuit.exec_ok hx hw (Nat.le_refl p.depth)
  rw [Sift.Format.gather_eq hx.last hh,p.span _ (Nat.le_refl _)]
  exact fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1

variable {I : Type} {e : Env I} {p : I → Circuit} {m : I → Wires}
  {w : I → Rows} {y : I → Tape} {d l n t : I → Nat}

theorem Sifter.choose (h : Sifter e p m)
    (hr : ∀ i, Supply (p i) (m i) (w i)) (hy : Instant e y)
    (hd : Stored e d (fun i => logData (p i) (m i) (w i))) :
    let a := fun i => (p i).run (m i) (w i) (y i)
    Eval e (fun i => (a i).val) (fun i => (a i).time) := by
  have hp : Placed e d (fun i => (p i).depth+1)
      (fun i => logRows (p i) (m i) (w i)) (fun i => (p i).depth+1) := hd
  obtain ⟨b,hb⟩ := hp.row (fun _ => Nat.le_refl _) h.depth (fun _ => Nat.lt_succ_self _)
  have hs : Shelf e (fun i => (p i).n (p i).depth)
      (fun i => ((p i).exec (m i) (w i) (p i).depth).val) := Stored.shelf hb
  have hn := (h.rows (Refines.refl _) h.depth (fun _ => Nat.le_refl _)).1
  have hm := hs.winner (p:=fun i => (p i).shape (p i).depth) h.room hn h.size h.last h.width
    (fun i => by dsimp; rw [(p i).span _ (Nat.le_refl _)]; exact h.dim _)
    (fun i k hk => Nat.lt_trans ((hr i).last k hk) (h.dim i)) hy
  exact hm.mono (fun _ => Nat.le_add_left _ _)

theorem Sifter.run (h : Sifter (e.showing l) p m)
    (hr : ∀ i, Supply (p i) (m i) (w i)) (hy : Instant (e.showing l) y)
    (hv : Emit (e.showing l) (fun i => bundle ((p i).n 0) (w i)) t)
    (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (hf : ∀ i, ((p i).run (m i) (w i) (y i)).time ≤ n i) :
    let a := fun i => (p i).run (m i) (w i) (y i)
    Eval e (fun i => (a i).val) (fun i => t i+(a i).time) := by
  let s := fun i => t i+((p i).run (m i) (w i) (y i)).time
  have hb (i) := log_bounds (p i) (m i) (w i) (t i) (y i)
  have hh := (h.record hr hv).atTime (s:=s) 2 (fun i => by
    have := (hb i).2; unfold s; omega)
  apply hh.use hd hl (fun i => Nat.le_trans (hb i).1 (hf i))
    (fun i => by have := (hb i).1; unfold s; omega)
  intro g hg hp
  exact ((h.pull hg).choose hr (hy.pull hg) hp).mono (fun _ => Nat.le_add_left _ _)

end RangeMode.AG

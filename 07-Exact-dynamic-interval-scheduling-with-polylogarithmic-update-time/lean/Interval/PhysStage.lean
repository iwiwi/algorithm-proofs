module

public import Interval.PhysCore

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def adding (w : Params) (h : Heap τ) (s : Control τ) (i : Job τ.T) : Operation τ :=
  let a := route w s.tree s.slots i
  let t := a.value.1
  let v := reframing w a.value.2.1 t h (h.length+1) s.stack
  let z := completing w t a.value.2.2 [i] v
  ⟨z.mem,z.value,call (a.code ⋄ .hold (2*(s.tree.size+1)+1) z.code)⟩

def removing (w : Params) (h : Heap τ) (s : Control τ) (k : Nat) : Operation τ :=
  let a := lookup s.slots w.w k
  match a.value with
  | none => ⟨h,⟨s,0⟩,call a.code⟩
  | some i =>
    let b := assign s.slots none w.w i.key
    let z := completing w s.tree b.value [] (popping w s.tree i h (h.length+1) s.stack)
    ⟨z.mem,z.value,call (a.code ⋄ b.code ⋄ z.code)⟩

def staging (w : Params) (h : Heap τ) (s : Control τ) : Edit τ.T → Operation τ
  | .put i => adding w h s i
  | .del k => removing w h s k

variable {w : Params} {h : Heap τ} {q : Control τ} {s : Core τ} {X : Times τ}
  {xs : Pool τ.T} {i : Job τ.T} {age c : Nat} {e : Edit τ.T}

theorem adding_ok (ok : Clean (boundFor w.n) h) (small : Narrow w)
    (rep : Represents w.n h q s) (act : Active w X age s xs c)
    (young : age < w.n) (key : i.key < w.n) :
    Runs (boundFor w.n) w.n h (adding w h q i) (Eval.adding w s i) := by
  obtain ⟨_,_,chain,_⟩ := act.ledger
  have good := Tree.insert_good (finish i) act.balanced chain.zone.axis.order
  let t := (s.tree.insert (finish i)).tree
  have size : leaves s.tree ≤ leaves t ∧ leaves t ≤ boundFor w.n := by
    have := act.size
    simp only [t,leaves,vertices_size act.balanced,vertices_size good.shape,good.size,boundFor]
    omega
  have r := reframing_ok w ok (lim _) size.2 size.1 (path_changes (finish i) s.tree)
    rep.root rep.boards (ample rep.root)
  have keys : Keys w.n [i] := by simpa [Keys] using! key
  have z := completing_ok w (s.slots.set (some i) w.w i.key) (lim _) size.2 r keys
    (by rw [reframing_length]; exact live_length act small)
  unfold t at z
  simp only [adding,Eval.adding,rep.tree,rep.slots,(route_ok w act.balanced s.slots i).eq]
  exact ⟨z.grow,z.out,z.heap,by simp only [z.code]⟩

theorem removing_ok (ok : Clean (boundFor w.n) h) (small : Narrow w)
    (rep : Represents w.n h q s) (act : Active w X age s xs c)
    (young : age < w.n) (mem : i ∈ xs) :
    Runs (boundFor w.n) w.n h (removing w h q i.key) (Eval.removing w s i.key) := by
  have size := live_leaves act (Nat.le_of_lt young)
  have r := popping_ok w i ok (lim _) size rep.root rep.boards (ample rep.root)
  have keys : Keys (τ:=τ) w.n [] := by simp [Keys]
  have z := completing_ok w (assign s.slots none w.w i.key).value (lim _) size r keys
    (by rw [popping_length]; exact live_length act small)
  simp only [removing,Eval.removing,rep.tree,rep.slots,(lookup_ok s.slots w.w i.key).eq,
    act.slots.get act.valid mem]
  exact ⟨z.grow,z.out,z.heap,by simp only [z.code]⟩

theorem staging_ok (ok : Clean (boundFor w.n) h) (small : Narrow w)
    (rep : Represents w.n h q s) (act : Active w X age s xs c)
    (young : age < w.n) (legal : Legal w.n xs e) :
    Runs (boundFor w.n) w.n h (staging w h q e) (Eval.staging w s e) := by
  cases e with
  | put i => exact adding_ok ok small rep act young legal.1
  | del k =>
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp legal
    exact removing_ok ok small rep act young mem

end Phys
end Interval.Live

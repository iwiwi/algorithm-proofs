module

public import Interval.PhysSweep

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

structure LayerRef (τ : Domain) where
  rank : Nat
  patch : Region τ
  next : Ptr τ

def peekF (h : Heap τ) : Ptr τ → Option (LayerRef τ)
  | .addr i => match h[i]? with
    | some ⟨.frame k,s⟩ => some ⟨k,⟨⟨s.a,s.b⟩,s.c,s.d,s.e⟩,s.f⟩
    | _ => none
  | _ => none

def current (h : Heap τ) (p : Ptr τ) : Base τ :=
  match peekF h p with
  | none => .empty _
  | some b => b.patch.main

def save (h : Heap τ) (r : Nat) (q : Region τ) (p : Ptr τ) :=
  push h (.frame r) {a:=q.main.tree,b:=q.main.starts,c:=q.mask,d:=q.ends,e:=q.bag,f:=p}

variable {B n i : Nat} {h : Heap τ} {p : Ptr τ} {f : Frame τ} {s : Frames τ}
  {u : Region τ} {t : Tree τ} {b : Book τ}

theorem current_ok (a : NamesF h p s) : BaseRep h (current h p) (Live.current s) := by
  cases a with
  | nilF => exact .empty h
  | frame e l r _ _ _ _ =>
    simp only [current,peekF,e]
    exact ⟨l,r⟩

theorem peek_nil (a : NamesF h p []) : peekF h p = none := by cases a; rfl

theorem unpack (ok : Clean B h) (z : NamesF h p (f::s)) (limit : level p < i+1) :
    ∃ r, peekF h p = some r ∧ r.rank = f.rank ∧ f.rank ≤ B ∧
      RegionRep h r.patch f.patch ∧ NamesF h r.next s ∧ level r.next < i := by
  cases z with
  | frame e a b c d t rest =>
    simp only [peekF,e]
    exact ⟨_,rfl,rfl,(ok.size _ _ e).1,⟨⟨a,b⟩,c,d,t⟩,rest,
      strict (ok.order _ _ e).2.2.2.2.2 limit⟩

theorem atom_frame (a : NamesF h p s) (B : Nat) : Atom B p := by
  cases a <;> trivial

theorem save_ok (ok : Clean B h) (lim : n ≤ B) (rank : i ≤ B)
    (head : RegionRep h u b) (data : Board n t b) (tail : NamesF h p s) :
    let m := save h i u p
    Grows B h m.mem 1 ∧ NamesF m.mem m.value (⟨i,b⟩::s) := by
  let c : Cell τ := ⟨.frame i,{a:=u.main.tree,b:=u.main.starts,c:=u.mask,d:=u.ends,e:=u.bag,f:=p}⟩
  have m := ok.push c
    ⟨head.main.tree.prior,head.main.starts.prior,head.mask.prior,head.ends.prior,
      head.bag.prior,tail.prior⟩
    ⟨rank,atom_index head.main.tree _,atom_dir head.main.starts data.here.main.starts _,
      atom_index head.mask _,atom_dir head.ends data.here.ends _,
      atom_owner head.bag data.here.slots lim,atom_frame tail _⟩
  exact ⟨m,.frame List.getElem?_concat_length (m.lift head.main.tree)
    (m.lift head.main.starts) (m.lift head.mask) (m.lift head.ends) (m.lift head.bag)
    (m.lift tail)⟩

abbrev StackOp (τ : Domain) := Op τ (Packet (Ptr τ))

structure Stacked (B n : Nat) (t : Tree τ) (h : Heap τ) (p : StackOp τ)
    (e : Proc (Packet (Frames τ))) : Prop where
  grow : Grows B h p.mem (5*e.value.heap)
  root : NamesF p.mem p.value.out e.value.out
  bound : Boards n t e.value.out
  heap : p.value.heap = e.value.heap
  code : p.code = e.code

end Phys
end Interval.Live

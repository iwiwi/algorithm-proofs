module

public import RangeMode.SiftCompare

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Pass

def tailSize (z : Pass) := z.replies*4
def resultSize (z : Pass) := z.replies*z.tailSize
def pieceSize (z : Pass) := z.p.size*z.resultSize
def lineSize (z : Pass) := z.q.size*z.pieceSize
def cells (z : Pass) := 2*z.lineSize

def table (z : Pass) :=
  pack z.lineSize fun s => pack z.pieceSize fun b =>
    pack z.resultSize fun c => pack z.tailSize fun A => pack 4 fun B =>
      (z.transition s b c A B).record

def lookup (z : Pass) (m : Mem) (s b c A B : Nat) :=
  let v₀ := view m (s*z.lineSize)
  let v₁ := view v₀ (b*z.pieceSize)
  let v₂ := view v₁ (c*z.resultSize)
  let v₃ := view v₂ (A*z.tailSize)
  Acc.fetch (view v₃ (B*4))

theorem lookup_eq {z : Pass} {m : Mem} {s b c A B : Nat} (hm : Agrees z.cells m z.table)
    (hs : s < 2) (hb : b < z.q.size) (hc : c < z.p.size)
    (ha : A < z.replies) (hd : B < z.replies) (hv : (z.transition s b c A B).full.length ≤ 2) :
    z.lookup m s b c A B = z.transition s b c A B :=
  Acc.fetch_eq (pack_at (pack_at (pack_at (pack_at (pack_at hm hs) hb) hc) ha) hd) hv

def answers (z : Pass) (f : Vec) : Mem :=
  pack z.p.size fun g c => z.reply f g c
def read (z : Pass) (m : Mem) (g c : Nat) := (view m (g*z.p.size) c).toNat

theorem read_eq {z : Pass} {m : Mem} {f : Vec} {n g c : Nat}
    (h : Agrees (n*z.p.size) m (z.answers f)) (hg : g < n) (hc : c < z.p.size) :
    z.read m g c = z.reply f g c := by
  rw [read,pack_at h hg _ hc]; rfl

structure Ready (z : Pass) (n : Nat) (x y : Vec) (m l r : Mem) : Prop where
  table : Agrees z.cells m z.table
  left : Agrees (n*z.p.size) l (z.answers x)
  right : Agrees (n*z.p.size) r (z.answers y)
  xl : ∀ k, x k < z.base
  yl : ∀ k, y k < z.base

def add (z : Pass) (m l r : Mem) (s g c : Nat) (a : Acc) :=
  a.join (z.lookup m s a.last c (z.read l g c) (z.read r g c))

def portionAt (z : Pass) (f : Mask) (s g : Nat) (xs : List Nat) :=
  lift (s*z.p.n) (z.trim f g xs)

theorem step {z : Pass} {n s g c : Nat} {x y : Vec} {m l r : Mem} {a : Acc}
    (h : z.Ready n x y m l r) (hs : s < 2) (hg : g < n) (hc : c < z.p.size)
    (ha : a.OK z.q) (hr : Range z.q.n (a.text z.q ++ z.portionAt (check x y) s g (z.p.read c))) :
    let v := z.add m l r s g c a
    v.OK z.q ∧ v.text z.q = a.text z.q ++ z.portionAt (check x y) s g (z.p.read c) := by
  let A := z.reply x g c
  let B := z.reply y g c
  have hh : z.merged s a.last c A B =
      z.q.read a.last ++ z.portionAt (check x y) s g (z.p.read c) := by
    rw [merged,portionAt,keep_eq h.xl h.yl hc]
  rw [Acc.text,List.append_assoc] at hr
  have hv : Range z.q.n (z.merged s a.last c A B) := by
    rw [hh]
    exact hr.sub (List.sublist_append_right ..)
  obtain ⟨ht,he,hl⟩ := run_ok ha.small hc hv
  dsimp only [add]
  rw [read_eq h.left hg hc,read_eq h.right hg hc,
    lookup_eq h.table hs ha.last hc (z.reply_small ..) (z.reply_small ..) hl]
  refine ⟨ha.join ht,?_⟩
  rw [Acc.join_text,he,hh,Acc.text,List.append_assoc]

end Pass

end RangeMode.Sift

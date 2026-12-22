module

public import RangeMode.AgScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc Pass)
open Thin

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Pass} {m l r : I → Mem} {v : I → List Nat} {s x y j u : I → Nat}
  {a : I → Acc}

structure Reply (e : Env I) (p : I → Pass) (m : I → Mem) : Prop where
  read : ∀ {J : Type} {g : Env J} {f : J → I} {j c : J → Nat}, Refines e g f →
    Know g j → Know g c → (∀ i, c i<(p (f i)).p.size) →
    Know g (fun i => (p (f i)).read (m (f i)) (j i) (c i))

theorem Reply.pull (h : Reply e p m) (hf : Refines e g f) :
    Reply g (fun j => p (f j)) (fun j => m (f j)) :=
  ⟨fun hg => h.read (hf.trans hg)⟩

theorem Reader.reply (h : Reader e m) (he : Room e) (hs : Addr e (fun i => (p i).p.size)) :
    Reply e p m :=
  ⟨fun hf hj hc _ => ((h.pull hf).move
    (hj.addr.mul (hs.pull hf) (he.pull hf))).nat hc⟩

structure Link (e : Env I) (p : I → Pass) (m l r : I → Mem) : Prop where
  room : Room e
  ps : Addr e (fun i => (p i).p.size)
  qs : Addr e (fun i => (p i).q.size)
  responses : Addr e (fun i => (p i).replies)
  blank : Know e (fun i => (p i).q.code [])
  table : Reader e m
  left : Reply e p l
  right : Reply e p r

theorem Link.pull (h : Link e p m l r) (hf : Refines e g f) :
    Link g (fun i => p (f i)) (fun i => m (f i)) (fun i => l (f i)) (fun i => r (f i)) :=
  ⟨h.room.pull hf,h.ps.pull hf,h.qs.pull hf,h.responses.pull hf,h.blank.pull hf,
    h.table.pull hf,h.left.pull hf,h.right.pull hf⟩

theorem Link.lookup (h : Link e p m l r) (hs : Know e s) (hx : Know e x)
    (hy : Know e y) (hj : Know e j) (hi : ∀ i, y i<(p i).p.size) :
    Carry e (fun i => (p i).lookup (m i) (s i) (x i) (y i)
      ((p i).read (l i) (j i) (y i)) ((p i).read (r i) (j i) (y i))) := by
  have he := h.room
  have four : Addr e (fun _ => 4) := he.two.capSum he.two he
  have tail := h.responses.mul four he
  have result := h.responses.mul tail he
  have piece := h.ps.mul result he
  have line := h.qs.mul piece he
  have ha := h.left.read (Refines.refl _) hj hy hi
  have hb := h.right.read (Refines.refl _) hj hy hi
  exact (((((h.table.move (hs.addr.mul line he)).move (hx.addr.mul piece he)).move
    (hy.addr.mul result he)).move (ha.addr.mul tail he)).move (hb.addr.mul four he)).carry he

theorem Link.scan (h : Link e p m l r) (hs : Know e s) (hj : Know e j)
    (hv : RandomList e v) (hi : ∀ i, ∀ c∈v i, c<(p i).p.size) (a : I → Acc) :
    let b := fun i => ((p i).scan (m i) (l i) (r i) (s i) (j i) (v i) (a i)).val
    Extend e a b (fun i => 2*(v i).length+(b i).full.length-(a i).full.length) := by
  let z := fun i => linkRule (p i) (m i) (l i) (r i) (s i) (j i) (v i)
  have hr : Rules e (fun i => (v i).length) z := by
    refine ⟨?_⟩
    intro J g f k x hf hk hu hx
    exact (h.pull hf).lookup (hs.pull hf) hx ((hv.pull hf).cell hk hu)
      (hj.pull hf) (fun i => hi _ _ (by rw [nth_in (hu i)]; exact List.getElem_mem _))
  have hy := hr.use hv.1 a
  simp only [z,roll_scan] at hy
  exact hy

end RangeMode.AG

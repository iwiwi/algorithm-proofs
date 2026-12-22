module

public import RangeMode.AgEmit

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y z d l n t s : I → Nat} {v w : I → List Nat} {u : I → Tape}

theorem Eval.act (h : Eval e x t) (k : Act (e.next x) u t) : Act e u t := by
  intro j ρ hp
  obtain ⟨b,C,hb⟩ := h j ρ hp
  obtain ⟨c,D,hc⟩ := k (j+1) _ hp.push
  refine ⟨b.seq c,C+D,?_⟩
  intro i r m hr hv
  obtain ⟨z,gz,ez,hz⟩ := hb _ _ _ hr hv
  obtain ⟨w,gw,ew⟩ := hc _ _ _ (hr.push hp ez hz) (gz.valid hv)
  rw [Nat.add_mul]
  exact ⟨w,gz.seq gw,(ew.weaken (Nat.le_succ _)).trans ez⟩

theorem Pad.next (h : Pad e d n) (x : I → Nat) : Pad (e.next x) d n :=
  ⟨⟨h.room.width,h.room.mem,h.room.high⟩,h.base.next x,h.low,h.fit⟩

theorem Pad.safe (h : Pad e d n) (hu : ∀ i, EqTo (d i) (u i) (e.m i)) :
    Pad (e.replace u) d n :=
  ⟨h.room.replace u,h.base.pull (e.hold hu),h.low,h.fit⟩

theorem Pad.used (h : Pad e d n) (v : I → List Nat) :
    Refines (e.showing d) (e.replace (poured e d v)) id :=
  e.keep h.visible h.room.mem (fun _ => spill_prefix (Nat.le_refl _))

theorem Pad.clear (h : Pad e d (fun i => (v i).length+1))
    (hp : ∀ i, 0<d i) (hz : ∀ i j, j<(v i).length+1 → e.m i (d i+j)=0) :
    Act (e.replace (poured e d v)) e.m (fun i => (v i).length) := by
  let n := fun i => (v i).length
  apply (h.stored.length.eval n).act
  let e' := (e.replace (poured e d v)).next n
  have hr : Pad e' d (fun i => n i+1) :=
    (h.safe (u:=poured e d v) (fun _ => spill_prefix (Nat.le_refl _))).next _
  have hn : Know (e'.showing d) n := Know.bound ((e.replace (poured e d v)).showing d) n
  have hl := hn.add hr.prefix.one (fun i => by
    have := (h.room.sees i)
    have := h.fit i
    change n i+1<2^(e.a i).w
    have hv := hp i
    dsimp [n]
    omega)
  have hc := (hr.region hl).fast (v:=fun _ _ => 0) ⟨fun _ _ => Know.zero _⟩
  apply (hc.atTime 2 (s:=n) (by intro i; omega)).congr
  intro i
  have he := paint_return (v:=nth (recode (v i))) (w:=fun _ => 0) (hz i)
  exact fun j _ => congrFun he j

theorem Scratch.pad (h : Scratch e d n) : Pad e d n := ⟨h.room,h.base,h.low,h.fit⟩

theorem Emit.use (h : Emit (e.showing d) v t) (hd : Scratch e d n)
    (hl : ∀ i, 0<d i) (hf : ∀ i, (v i).length+1≤n i) (ht : ∀ i, (v i).length≤t i)
    (k : ∀ {g : Env I}, Refines (e.showing d) g id → Stored g d v → Eval g x t) :
    Eval e x t := by
  have hp := hd.pad.shrink hf
  have hn := h (Refines.refl _) hp
  exact hn.scratch (k (hp.used v) hp.stored)
    ((hp.clear hl (fun i j hj => hd.zero i j (Nat.lt_of_lt_of_le hj (hf i)))).mono ht)

def RandomList (e : Env I) (v : I → List Nat) : Prop :=
  Know e (fun i => (v i).length) ∧
  Access e (fun i => (v i).length) (fun i => nth (v i)) (fun _ => 0)

theorem RandomList.pull (h : RandomList e v) (hf : Refines e g f) :
    RandomList g (fun j => v (f j)) :=
  ⟨h.1.pull hf,⟨fun hg hx hi => h.2.get (hf.trans hg) hx hi⟩⟩

theorem Stored.random (h : Stored e d v) : RandomList e v :=
  ⟨h.length,⟨fun hf hx hi => (h.pull hf).cell hx hi⟩⟩

end RangeMode.AG

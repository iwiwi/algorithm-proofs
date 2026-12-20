module

public import Interval.LiveSeamEval

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

def dyeL (t : Table τ) (v : Value τ) : Proc (Rope τ) :=
  let m := edgePoint true t.full
  match m.value with
  | none => ⟨.run (some v),call m.code⟩
  | some k =>
    let a := cutL k t.mask
    let r := merging k a.value (.run (some v))
    ⟨r.value,call (m.code ⋄ a.code ⋄ r.code)⟩

theorem dyeL_ok (t : Table τ) (v : Value τ) :
    Performs (dyeL t v) (dyeEnd t v) := by
  obtain ⟨a,b,c⟩ := edgePoint_ok true t.full
  simp only [dyeL,dyeEnd,a]
  cases (border true t.full).1 with
  | none => exact ⟨rfl,by simp only [call_time,b]; omega,by simp only [call_high]; omega⟩
  | some k =>
    obtain ⟨e,f,g⟩ := cutL_ok k t.mask
    obtain ⟨u,w,q⟩ := merging_ok k (Rope.before k t.mask).tree (.run (some v))
    simp only [e]
    exact ⟨u,by simp only [call_time,Trace.time,b,f,w]; omega,
      by simp only [call_high,Trace.high]; omega⟩

def dyeR (t : Table τ) (v : Value τ) : Proc (Rope τ) :=
  let m := edgePoint false t.full
  match m.value with
  | none => ⟨.run (some v),call m.code⟩
  | some k =>
    let a := cutR k t.mask
    let r := merging k (.run (some v)) a.value
    ⟨r.value,call (m.code ⋄ a.code ⋄ r.code)⟩

theorem dyeR_ok (t : Table τ) (v : Value τ) :
    Performs (dyeR t v) (dyeStart t v) := by
  obtain ⟨a,b,c⟩ := edgePoint_ok false t.full
  simp only [dyeR,dyeStart,a]
  cases (border false t.full).1 with
  | none => exact ⟨rfl,by simp only [call_time,b]; omega,by simp only [call_high]; omega⟩
  | some k =>
    obtain ⟨e,f,g⟩ := cutR_ok k t.mask
    obtain ⟨u,w,q⟩ := merging_ok k (.run (some v)) (Rope.after k t.mask).tree
    simp only [e]
    exact ⟨u,by simp only [call_time,Trace.time,b,f,w]; omega,
      by simp only [call_high,Trace.high]; omega⟩

def spreading (k : Point τ) (l r : Table τ) (v : Value τ) : Proc (Rope τ) :=
  let a := dyeL l v
  let b := dyeR r v
  let t := merging k a.value b.value
  ⟨t.value,call (a.code ⋄ b.code ⋄ t.code)⟩

theorem spreading_ok (k : Point τ) (l r : Table τ) (v : Value τ) :
    Performs (spreading k l r v) (spread k l r v) := by
  obtain ⟨a,b,c⟩ := dyeL_ok l v
  obtain ⟨e,f,g⟩ := dyeR_ok r v
  obtain ⟨u,w,q⟩ := merging_ok k (dyeEnd l v).tree (dyeStart r v).tree
  simp only [spreading,spread,a,e]
  exact ⟨u,by simp only [call_time,Trace.time,b,f,w,Nat.add_assoc],
    by simp only [call_high,Trace.high]; omega⟩

def masking (k : Point τ) (l r : Table τ) : Proc (Rope τ) :=
  let u := firstTag r.full
  let v := firstTag r.mask
  let selected := if sameTag l.full.edge u.value then pick l.mask.edge v.value else none
  let s := match selected with
    | none => merging k l.mask r.mask
    | some z => spreading k l r z
  ⟨s.value,call (u.code ⋄ v.code ⋄ s.code)⟩

theorem masking_ok (k : Point τ) (l r : Table τ) :
    Performs (masking k l r) (joinMask k l r) := by
  obtain ⟨a,b,c⟩ := firstTag_ok r.full
  obtain ⟨e,f,g⟩ := firstTag_ok r.mask
  simp only [masking,joinMask,a,e]
  cases (if sameTag l.full.edge (front r.full).1 then pick l.mask.edge (front r.mask).1 else none) with
  | none =>
    obtain ⟨u,w,q⟩ := merging_ok k l.mask r.mask
    exact ⟨u,by simp only [call_time,Trace.time,b,f,w,Nat.add_assoc],
      by simp only [call_high,Trace.high]; omega⟩
  | some z =>
    obtain ⟨u,w,q⟩ := spreading_ok k l r z
    exact ⟨u,by simp only [call_time,Trace.time,b,f,w,Nat.add_assoc],
      by simp only [call_high,Trace.high]; omega⟩

def fusing (k : Point τ) (l r : Table τ) : Proc (Table τ) :=
  let a := merging k l.full r.full
  let b := masking k l r
  ⟨⟨b.value,a.value⟩,call (a.code ⋄ b.code)⟩

abbrev Produces (z : Proc (Table τ)) (m : Built τ) := Exact z m.out m.steps m.steps

theorem fusing_ok (k : Point τ) (l r : Table τ) :
    Produces (fusing k l r) (fuse k l r) := by
  obtain ⟨a,b,c⟩ := merging_ok k l.full r.full
  obtain ⟨e,f,g⟩ := masking_ok k l r
  simp only [fusing,fuse,a,e]
  exact ⟨rfl,by simp only [call_time,Trace.time,b,f,Nat.add_assoc],
    by simp only [call_high,Trace.high]; omega⟩

end Eval
end Interval.Live

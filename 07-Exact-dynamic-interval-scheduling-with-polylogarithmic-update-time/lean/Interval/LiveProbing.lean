module

public import Interval.LiveReading

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

def probing (u v : Face τ) (a b : Point τ) : Proc (Option (Point τ)) :=
  let i := inspectFace u a
  let j := inspectFace u b
  let k := ask u a b i.value j.value
  let front := Trace.visit ⋄ i.code ⋄ j.code ⋄ k.code
  match k.value with
  | some y =>
    let r := inspectFace v y
    ⟨some r.value.last,front ⋄ r.code⟩
  | none =>
    let x := i.value.last
    let y := j.value.last
    let s := inspectFace v x
    let t := inspectFace v y
    let r := ask v x y s.value t.value
    ⟨r.value,front ⋄ s.code ⋄ t.code ⋄ r.code⟩

theorem probing_ok (u v : Face τ) (a b : Point τ) :
    Visits (probing u v a b) (Live.probe u v a b) (probeCost u v a b) := by
  obtain ⟨i,it,ih⟩ := face_ok u a
  obtain ⟨j,jt,jh⟩ := face_ok u b
  obtain ⟨k,kt,kh⟩ := ask_ok u a b (u.read a) (u.read b)
  simp only [probing,i,j,k,Live.probe,probeCost]
  cases u.ask a b (u.read a) (u.read b) with
  | some y =>
    obtain ⟨r,rt,rh⟩ := face_ok v y
    exact ⟨by simp only [r],by simp only [Trace.time,it,jt,kt,rt,Nat.add_assoc],
      by simp only [Trace.high]; omega⟩
  | none =>
    obtain ⟨s,st,sh⟩ := face_ok v (u.read a).last
    obtain ⟨t,tt,th⟩ := face_ok v (u.read b).last
    obtain ⟨r,rt,rh⟩ := ask_ok v (u.read a).last (u.read b).last
      (v.read (u.read a).last) (v.read (u.read b).last)
    simp only [s,t]
    exact ⟨r,by simp only [Trace.time,it,jt,kt,st,tt,rt,Nat.add_assoc],
      by simp only [Trace.high]; omega⟩

def both (u v : Face τ) (c k : Nat) (z : Point τ) : Proc (Point τ) :=
  let r := seekFace v (k-c) z
  let l := seekFace u c r.value
  ⟨l.value,.visit ⋄ r.code ⋄ l.code⟩

theorem both_ok (u v : Face τ) (c k : Nat) (z : Point τ) :
    Visits (both u v c k z) (lift u.seek v.seek c k z) (bothCost u v c k z) := by
  obtain ⟨r,rt,rh⟩ := seekFace_ok v (k-c) z
  obtain ⟨l,lt,lh⟩ := seekFace_ok u c (v.seek (k-c) z)
  simp only [both,r,lift,bothCost]
  exact ⟨l,by simp only [Trace.time,rt,lt,Nat.add_assoc],by simp only [Trace.high]; omega⟩

def plain (t : Rope τ) (z : Point τ) : Proc (Value τ) :=
  let p := point z t
  ⟨p.value.getD ⟨0,z⟩,p.code⟩

theorem plain_ok (t : Rope τ) (z : Point τ) :
    Visits (plain t z) (t.read z) (Tick.get z t) := by
  obtain ⟨a,b,c⟩ := point_ok z t
  exact ⟨by simp only [plain,a,Rope.read],b,c⟩

end Eval
end Interval.Live

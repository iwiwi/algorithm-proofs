module

public import Interval.LiveSplice

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- Setup retains the input jobs. The first scan counts and copies
them to a consumable buffer. The mapped tokens feed the median call.
The trie lives in its own address range. -/
def setup (w : Params) (xs : Pool τ.T) : Proc (Tree τ × Slots τ) :=
  let a := ordered xs
  let ys := a.value.map finish
  let b := selectTree xs.length ys
  let c := tabulate w xs
  ⟨(b.value,c.value),call (.hold xs.length (
    .hold xs.length (scanList xs) ⋄ a.code ⋄
    .hold (2*xs.length) (scanList a.value) ⋄ b.code ⋄
    .hold xs.length c.code))⟩

theorem setup_ok (w : Params) (xs : Pool τ.T) :
    Meets (setup w xs) (initial xs,dictionary w xs)
      (Meter.setup w xs.length ((arrange xs).map finish))
      (8*(xs.length+1)+line w) := by
  obtain ⟨a,s,h⟩ := ordered_ok xs
  obtain ⟨b,t,q⟩ := selectTree_ok xs.length ((arrange xs).map finish)
  obtain ⟨c,r,m⟩ := tabulate_ok w xs
  have len : (arrange xs).length = xs.length := List.length_mergeSort _
  rw [List.length_map,len] at q
  simp only [setup,initial,a,b,c]
  refine ⟨rfl,?_,?_⟩
  · simp only [call_time,Trace.time,scan_time,r,len,Meter.setup]; omega
  · simp only [call_high,Trace.high,scan_high]; omega

/-- Only the new route is needed after returning. Retiring the old
path visits all replaced cells and leaves the shared children alone. -/
def route (w : Params) (t : Tree τ) (s : Slots τ) (i : Job τ.T) :
    Proc (Tree τ × Path × Slots τ) :=
  let a := inserting (finish i) t
  let b := assign s (some i) w.w i.key
  ⟨(a.value.1.tree,a.value.2,b.value),call (a.code ⋄
    .hold (2*(t.size+1)) (retire t a.value.2 ⋄ b.code))⟩

theorem route_ok (w : Params) {t : Tree τ} (bal : t.balanced) (s : Slots τ)
    (i : Job τ.T) :
    let x := finish i
    let g := t.insert x
    let a := path x t
    Meets (route w t s i) (g.tree,a,s.set (some i) w.w i.key)
      (Meter.putPrice w x t a g.moved.length)
      (12*(t.size+1)+line w) := by
  obtain ⟨a,b,c⟩ := inserting_ok bal (finish i)
  obtain ⟨e,f,h⟩ := retire_ok bal (finish i)
  obtain ⟨q,r,m⟩ := assign_ok s (some i) w.w i.key
  simp only [route,a,q]
  refine ⟨rfl,?_,?_⟩
  · simp only [call_time,Trace.time,e,r,Meter.putPrice,line]; omega
  · simp only [call_high,Trace.high,line]; omega

theorem route_slack (w : Params) {t : Tree τ} (bal : t.balanced) (s : Slots τ)
    (i : Job τ.T) :
    let x := finish i
    1+(route w t s i).code.time ≤
      Meter.putPrice w x t (path x t) (t.insert x).moved.length := by
  obtain ⟨a,b,_⟩ := inserting_ok bal (finish i)
  have e := (retire_ok bal (finish i)).1
  have r := (assign_ok s (some i) w.w i.key).ticks
  simp only [route,a,call_time,Trace.time,e,r,Meter.putPrice,line]
  omega
end Eval
end Interval.Live

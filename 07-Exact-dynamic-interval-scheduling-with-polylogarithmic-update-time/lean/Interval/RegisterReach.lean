module

public import Interval.RegisterBanks

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

variable {x y : Config τ .finished} {t h m j : Nat}
   {a : Port} {v u : Done τ}

theorem arrive (s : Steps (program τ) x y t h) : after x t = y := by
  induction s with
  | one => rfl
  | append _ _ il ir => rw [Storage.after_add,il,ir]

theorem terminal (r : after x t = .halt v) (le : t ≤ m) : after x m = .halt v := by
  induction le with
  | refl => exact r
  | step _ ih => rw [after,ih]; rfl

theorem before (r : after x t = .halt v) {i : Instr τ a} {s : Stack τ .finished a}
    (e : after x j = .live i s) : j < t := by
  by_cases lt : j < t
  · exact lt
  · rw [terminal r (by omega)] at e; contradiction

theorem equal (r : after x t = .halt v) (e : after x j = .halt u) : v = u := by
  have eq := terminal r (Nat.le_max_left t j)
  rw [terminal e (Nat.le_max_right t j)] at eq
  exact (Config.halt.inj eq).symm

theorem retval {q : Req τ .finished} (r : after (.live (.go q) .empty) t = .halt v)
    (f : Fires q u m h) : v = u := by
  obtain ⟨_,_,s,_,_⟩ := f
  exact equal r (arrive (s.steps .empty))

theorem invokes {q : Req τ a} {v : Payload τ a}
    (r : Fires q v m h) (k : Frame τ a .finished) :
    ∃ i, after (.live (.push q k) .empty) i =
      .live (resume k v) .empty := by
  obtain ⟨d,f,s,_,_⟩ := r
  refine ⟨1+d,?_⟩
  rw [Storage.after_add]
  exact arrive (s.steps (.more k .empty))

/-- The state directly after the decision to retain, refresh or reset.
The transient control value is exact even when the public result
discards this entire bank. -/
theorem stage_at (w : Params) (s : State τ) (e : Edit τ.T) (bal : s.ctl.tree.balanced) :
    let u := effective w
    let z := Phys.staging u s.mem s.ctl e
    ∃ j, after (entry w (.edit s e)) j =
      .live (k_settle u s.age s.seed s.delta (erase z)) .empty := by
  obtain ⟨i,first⟩ := invokes (depth_ok w) (.staged w s e)
  obtain ⟨j,second⟩ := invokes (stage_ok (effective w) s.mem s.ctl e bal)
    (.settle (effective w) s.age s.seed s.delta)
  simp only [resume,k_staged,parameters_ok,(param_ok w).eq] at first
  refine ⟨1+i+j,?_⟩
  rw [Storage.after_add,Storage.after_add (entry ..)]
  change after (after (.live (.push (.width w.n w.w) (.staged w s e)) .empty) i) j = _
  rw [first]
  exact second

end Registers
end Engine
end Interval.Live

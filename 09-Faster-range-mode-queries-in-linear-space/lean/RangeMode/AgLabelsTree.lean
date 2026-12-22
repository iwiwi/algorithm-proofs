module

public import RangeMode.AgFields

@[expose] public section

namespace RangeMode.AG
open Rule Bulk Digits

variable {I : Type} {e : Env I} {a : I → Band.Params} {x y u v : I → Nat}

theorem Timing.own (h : Timing e a) (hx : Know e x) (hy : Know e y) :
    Know e (fun i => Rule.own (a i).H.m (x i) (y i)) :=
  (((hx.mod h.rowSize).addr.pair (hy.mod h.colSize).addr h.colSize.addr h.room)).know
    (h.nat (fun i => Nat.le_trans (Nat.le_of_lt (own_lt ..)) (private_N (a i))))

theorem Timing.branch (h : Timing e a) (hx : Know e x) (hy : Know e y)
    (hu : Know e u) (hv : Know e v) (ha : ∀ i, u i<2) (hb : ∀ i, v i<3) :
    Know e (fun i => Rule.shared (a i).H.m (x i) (y i) (u i) (v i)) := by
  have hw := h.nat (x:=fun i => Rule.shared (a i).H.m (x i) (y i) (u i) (v i))
    (fun i => Nat.le_trans (Nat.le_of_lt (shared_lt _ _ _ (ha i) (hb i))) (common_N _))
  obtain ⟨c,hc⟩ := h.fixed
  have hm (i) : (a i).H.m=c.m := congrArg Core.m (hc i)
  have h₁ := (hx.mod h.rowSize).switch (fun _ => 0) h.room (P:=Rule.rowSize c.m)
    (fun i => by rw [hm]; exact Nat.mod_lt _ (row_pos _))
  have h₂ := (hy.mod h.colSize).switch (fun _ => 0) h.room (P:=Rule.colSize c.m)
    (fun i => by rw [hm]; exact Nat.mod_lt _ (col_pos _))
  have h₃ := hu.switch (fun _ => 0) h.room ha
  have h₄ := hv.switch (fun _ => 0) h.room hb
  let op := fun i j => sharedId c.m (highDigit c.m i) (lowDigits c.m i) j
  have hs := ((h₁.zip h₂ op).zip h₃ (fun F a => F a)).zip h₄ (fun F b => F b)
  apply Switch.nat _ hw
  apply hs.congr
  intro i
  unfold Rule.shared op
  rw [hm]

theorem Know.toggle {b : I → Bool} (h : Know e (fun i => Probe.bit (b i))) (he : Room e) :
    Know e (fun i => Probe.bit (!b i)) := by
  apply (he.one.sub h).congr
  intro i; cases b i <;> rfl

end RangeMode.AG

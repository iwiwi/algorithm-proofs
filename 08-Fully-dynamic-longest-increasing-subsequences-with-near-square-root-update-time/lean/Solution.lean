module

public import DynamicLIS.RamMain

@[expose] public section

/-! From the compiler invariant to the independent, numeric statement.
Neither reachability nor the resource checks in the conclusion mention
the compiler, its syntax trees or the algorithm's representation invariant. -/

set_option autoImplicit false

namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {n b C : Nat}

theorem CPU.read_eq (s : CPU K) (P : List Code) :
    (s.numeric P).reads = s.readable := by
  rcases s with ⟨B,l,c⟩
  cases c <;> rfl

theorem CPU.stores_eq (s : CPU K) (P : List Code) :
    (s.numeric P).stores = s.writes := by
  rcases s with ⟨B,l,c⟩
  cases c with
  | run => rfl
  | ret =>
    cases l with
    | nil => rfl
    | cons f _ => cases f <;> rfl

theorem Frame.bounded_eq (f : Frame K) (W : Nat) :
    f.bounded W = f.view.safe W := by cases f <;> rfl

theorem fixed_banks {R S : Buffer K}
    (h : Band (arena n) (arena n) R ∧ Band (arena n) (arena n) S) :
    Fixed n R S :=
  ⟨Nat.le_antisymm h.1.2 h.1.1, Nat.le_antisymm h.2.2 h.2.1⟩

theorem Stage.guards [LT K] [DecidableLT K] {s : Stage K} (hv : Valid (arena n) n b s)
    (hr : Readable s) (hw : Writable s) :
    (s.lower program).guarded n (limit b) := by
  obtain ⟨hres,hs,_⟩ := hv
  cases s <;> simp only [Stage.lower,Engine.guarded,Reserved,Stage.view,Phase.safe,
    Readable,Writable] at hres hs hr hw ⊢
  · exact ⟨fixed_banks hres,hs⟩
  · exact ⟨fixed_banks hres,hw,hs⟩
  · exact ⟨fixed_banks hres,hw,hs⟩
  · rw [CPU.halt_iff,CPU.return_same,CPU.stores_eq,CPU.read_eq,Frame.bounded_eq]
    exact ⟨fixed_banks hres,hs.1,hr.1,hr.2,hw⟩
  · exact ⟨fixed_banks hres,hr,hw,hs⟩
  · exact ⟨fixed_banks hres,hr,hs⟩

theorem Stage.active_eq (s : Stage K) (P : List Code) :
    (s.lower P).active = s.view.space := by
  cases s with
  | run f u =>
    cases f <;> simp [Stage.lower,Engine.active,Frame.held,Stage.view,Phase.space,
      Frame.view,Mode.held,CPU.numeric,CPU.view,State.space,Bank.view,Buffer.view]
  | _ => rfl

theorem peak_link (n : Nat) : peak (link program) n = peakWords n := by
  have eqSize (P : List Code) : peak (link P) n = 5*arena n + romCost P := by
    change 5*arena n + 4*(assemble P).size = 5*arena n + 4*P.length
    rw [assemble_size]
  exact eqSize program

theorem Audited.numeric [LT K] [DecidableLT K] {s : Engine K} (h : Audited (link program) n b s) :
    Within (link program) n b s := by
  refine ⟨by rw [peak_link]; exact h.memory,h.contents,h.control,?_⟩
  have h48 : 48 ≤ arena n := by
    have := scale_min n
    unfold arena
    omega
  obtain ⟨v,rfl,hv,hp⟩ := h.access
  cases v with
  | plan => exact ⟨hv,h48⟩
  | fill =>
    obtain ⟨ha,hb,hc,hd⟩ := hv
    exact ⟨⟨ha,hb,hc,hd,by intro; constructor <;> omega⟩,h48⟩
  | active s =>
    exact ⟨Stage.guards hv hp.1 hp.2.1,by rw [Device.lower,Stage.active_eq]; exact hv.activeSpace⟩

variable [LT K] [DecidableLT K]

theorem Costed.numeric {s : Engine K} {u : Nat} {post out : Nat → Storage K → Prop}
    (h : Costed (link program) n b s u post)
    (f : ∀ t D, Reply (link program) s t D → post t D → out t D) :
    Execution (link program) n b s u out := by
  refine ⟨h.1,?_⟩
  intro t D hr
  obtain ⟨ht,hi,hp⟩ := h.2 t D hr
  exact ⟨ht,fun i le => (hi i le).numeric,f t D hr hp⟩

theorem Against.play {w : List K} {h : Nat} {D : Storage K} {p : Policy K n w h}
    (ha : Against (link program) C n b D p) :
    Play (link program) C n b D p := by
  induction p generalizing D with
  | stop => trivial
  | send e he more ih =>
    rw [Play]
    rw [Against] at ha
    exact ha.numeric (fun t E _ hv => ⟨hv.1,ih t E hv.2⟩)

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [DecidableLE K]

/-- The internal invariant holds on *all* reachable states, by induction
on the actual first replies, including the one from a cold start. -/
theorem Reached.resident {code : Layout} {D : Storage K} {w : List K}
    (r : Reached code n D w) (g : FullyDynamic K code C n b) :
    Resident n b D w := by
  induction r with
  | start hw hr => exact ((g.preprocess _ hw).2 _ _ hr).2.2.1
  | next _ he hr ih => exact ((g.edit _ _ ih _ he).2 _ _ hr).2.2.1

theorem FullyDynamic.guarantee (g : FullyDynamic K (link program) C n b) :
    Guarantee K (link program) C n b := by
  refine ⟨g.scale,g.root,by rw [peak_link]; exact g.bounds,?_,?_,?_,?_⟩
  · intro w hw
    exact (g.preprocess w hw).numeric (fun _ _ r h => ⟨.start hw r,h.2⟩)
  · intro D w hr
    rw [peak_link]
    exact g.read D w (hr.resident g)
  · intro D w hr e he
    exact (g.edit D w (hr.resident g) e he).numeric (fun _ _ r h => ⟨.next hr he r,h.2⟩)
  · intro w hw h p
    exact (g.histories w hw h p).numeric (fun _ _ _ hv => ⟨hv.1,hv.2.play⟩)

/-- One layout and one constant work for all capacities. The block scale
is chosen before the ordered alphabet, input and adaptive requests. -/
theorem uniform_dynamic_lis :
    ∃ (code : Layout) (C : Nat), code.valid ∧ ∀ n : Nat, ∃ b : Nat, ∀ (K : Type)
      [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
      [DecidableLE K], Guarantee K code C n b := by
  obtain ⟨code,C,rfl,hc,h⟩ := compiled_dynamic_lis
  refine ⟨link program,C,hc,?_⟩
  intro n
  obtain ⟨b,hb⟩ := h n
  refine ⟨b,?_⟩
  intro K _ _ _ _ _ _
  exact (hb K).guarantee

end DynamicLIS.Square.RAM

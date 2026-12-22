module

public import RangeMode.AgImageLayout

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def logical (r : Tape) := fun i => r (user i)

/-- The whole family of continuations after the low-frequency search,
including both outcomes of saturation. -/
structure CallState (c : Bulk.Core) where
  a : Band.Params
  A : List Nat
  l : Nat
  z : Nat
  r : Tape
  m : Tape
  scale : Fine.Linked c A.length a
  low : l<z
  high : z≤A.length
  index : StoredIndex A a m
  zero : ∀ i, kept A.length≤i → m i=0
  report : Fine.Report A a.B l z (logical r)

namespace CallState

variable {c : Bulk.Core}

def line (s : CallState c) := kept s.A.length
def env (c : Bulk.Core) : Env (CallState c) where
  a s := queryArena s.A.length s.a
  d := 32
  r s := s.r
  m s := s.m
  seen s := s.line+querySpace s.a

def base (c : Bulk.Core) := (env c).showing line
def result (s : CallState c) := (Fine.answer s.a.board s.A.length (Fine.data s.a.board s.A)
  ⟨0,s.r,s.m⟩).val

theorem positive (s : CallState c) : 0<s.line := Nat.mul_pos (by decide) s.scale.clock.pos

theorem room (c : Bulk.Core) : Room (env c) := by
  refine ⟨?_,fun _ => Nat.le_refl _,fun i => Nat.le_of_lt (arena_small i.scale)⟩
  intro i
  exact Nat.lt_trans (by unfold kept; have := i.scale.clock.pos; omega) (kept_fits i.scale)

theorem baseRoom (c : Bulk.Core) : Room (base c) :=
  ⟨(room c).width,fun _ => Nat.le_add_right ..,(room c).high⟩

theorem length (c : Bulk.Core) : Know (base c) (fun s => s.A.length) :=
  (Know.reg _ 0 (by exact Nat.zero_lt_succ _)).congr fun i => i.report.h0

theorem lineWord (c : Bulk.Core) : Word (base c) line := fun i => kept_fits i.scale

theorem knownLine (c : Bulk.Core) : Know (base c) line :=
  (length c).constantMul 16384 (lineWord c)

theorem scratch (c : Bulk.Core) :
    Scratch (env c) line (fun i => querySpace i.a) :=
  ⟨room c,knownLine c,fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,
    fun i _ _ => i.zero _ (Nat.le_add_right ..)⟩

theorem fieldPos (s : CallState c) (j : Nat) (hj : j≤5) :
    Concrete.cap s.A.length+j<s.line := by
  have := s.scale.clock.pos
  unfold line kept Concrete.cap; omega

theorem location (c : Bulk.Core) (j : Nat) (hj : j≤5) :
    Know (base c) (fun i => Concrete.cap i.A.length+j) := by
  have hl := lineWord c
  have hw := hl.le (fun i => Nat.le_of_lt (i.fieldPos j hj))
  exact ((length c).constantMul 128 (hw.le fun _ => Nat.le_add_right ..)).add
    (Know.lit j (hw.le fun _ => Nat.le_add_left ..)) hw

theorem header (c : Bulk.Core) (j : Nat) (hj : j<5) :
    Know (base c) (fun i => i.m (Concrete.cap i.A.length+j)) :=
  (baseRoom c).load (location c j (Nat.le_of_lt hj)) fun i => i.fieldPos _ (Nat.le_of_lt hj)

theorem timing (c : Bulk.Core) : Timing (base c) CallState.a :=
  ⟨⟨baseRoom c,fun i => word i.scale,
    (header c 0 (by decide)).congr (fun i => i.index.q),
    (header c 1 (by decide)).congr (fun i => i.index.b),
    (header c 2 (by decide)).congr (fun i => i.index.r),
    (header c 3 (by decide)).congr (fun i => i.index.v)⟩,c,fun i => i.scale.schedule.core⟩

theorem loaded (c : Bulk.Core) :
    Loaded (base c) (fun i => imageBase i.A.length) (fun i => Fine.data i.a.board i.A) :=
  ⟨baseRoom c,location c 5 (by decide),(header c 4 (by decide)).congr (fun i => i.index.size),
    fun i => fitsImage i.scale,fun i => i.index.copy⟩

theorem indexing (c : Bulk.Core) : Indexing (base c) CallState.a CallState.A :=
  (timing c).toScalars.indexing (fun i => link_small i.scale) (loaded c).reader

end CallState

end RangeMode.AG

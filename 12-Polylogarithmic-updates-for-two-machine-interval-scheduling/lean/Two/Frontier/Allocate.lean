module
public import Two.Frontier.Probe

@[expose] public section
namespace Two.Machine
open Cell Keys

variable {I α β : Type} {D : Context I} {c : I → Zone} {m : I → Nat}

def childFields (c : Zone) := pair (fields (c.kid false)) (fields (c.kid true))

/-- Compute the two requests together. The parent runs forward from
zero, backward from the resulting output and forward from one past
the resulting tip. The left part runs forward once from the tip. -/
def Nav.allocate (v : Nav 1 D c)
    (a : Probe 2 D m (fun i => (c i).P) (fun i => (c i).jobs) α)
    (b : Probe 2 D m (fun i => (c i).P) (fun i => (c i).subjobs false) β) :
    Work 2 D m (fun i => childFields (c i)) := by
  apply (a.forward (Word.int D 0)).save
  intro E e x
  apply ((a.atCtx e).backward x).save
  intro F f y
  have q := e.comp f
  apply ((a.atCtx q).forward (y.add (Word.int F 1))).save
  intro G g z
  have w := q.comp g
  have p := a.per.atCtx w
  have same : Test 2 G (fun i => synced (c i).P (first (c i).P (c i).jobs)) :=
    (z.mod p.read).test ((x.atCtx (f.comp g)).mod p.read)
  have tip := y.atCtx g
  apply ((b.atCtx w).forward tip).save
  intro K k h
  have r := w.comp k
  have p := p.atCtx k
  have u := same.atCtx k
  have l := (SignalRead.option u (.constant (tip.atCtx k)) (.empty K)).norm p
  have t := (SignalRead.option u (.constant h) (.empty K)).norm p
  have s := v.atCtx r
  have left : SignalRead 2 K (fun i => (c i).lower false) := l
  have right : SignalRead 2 K (fun i => (c i).lower true) := by
    apply t.eq
    intro i
    simp only [Zone.lower,Zone.focus,Zone.tag,chooseSignal,pass,ite_true,id_eq]
    split <;> rfl
  exact ((s.below false _ left.read).both
    (s.below true _ right.read)).weaken a.read.read.pos

theorem Nav.jobCount {δ : Nat} (v : Nav δ D c) : Short D (fun i => (c i).jobs.length) := by
  have y : ∀ i, Inside ((c i).P*(c i).P) ((c i).t.range (c i).z (c i).h) :=
    fun i x j => (v.ok i).valid.inside x ((Tape.mem_range ..).mp j).1
  have z := v.per.square.card y
  simpa only [Zone.jobs,Tape.region,List.length_map,Keys.down,List.length_reverse,Keys.size] using z

end Two.Machine

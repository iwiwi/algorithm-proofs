module
public import Two.Frontier.CounterRun

@[expose] public section

variable {δ : Nat}

namespace Two

open Machine Keys Cell

theorem Tape.Within.blank (P : Int) : Tape.blank.Within P := fun _ m => (not_mem _ m).elim

def Tape.report (P : Int) (t : Tape) :=
  answer P (first P (t.jobs P) 0) (diag P (t.jobs P) 0)

theorem Tape.Edits.entries {t u : Tape} {s : Keys} (e : t.Edits u s)
    {z : Int} (m : z ∉ s) :
    t.dom.entries (fun x => num (t.start x)) z =
      u.dom.entries (fun x => num (u.start x)) z := by
  simp [Keys.entries,(e _ m).1,(e _ m).2]

theorem Tape.erase_bytes (t : Tape) (x : Int) :
    dict (Machine.put (t.dom.entries (fun z => num (t.start z))) x .nil) = (t.erase x).bytes := by
  have g : (t.erase x).dom.entries (fun z => num ((t.erase x).start z)) x = .nil := by
    simp [Keys.entries]
  rw [← g]; exact put_read (fun _ h => (t.erase_edits x).entries (by simpa using h))

theorem Tape.change_bytes (t : Tape) (e : Edit) :
    dict (Machine.put (t.dom.entries (fun z => num (t.start z))) e.key
      (if e.add then pair (num e.val) .nil else .nil)) = (t.change e).bytes := by
  have g : (t.change e).dom.entries (fun z => num ((t.change e).start z)) e.key =
      if e.add then pair (num e.val) .nil else .nil := by
    simp only [Keys.entries,(change_key t e).1,(change_key t e).2]
    split <;> rfl
  rw [← g]; exact put_read (fun _ h => (t.change_edits e).entries (by simpa using h))

namespace Machine

variable {I J : Type} {D : Context I} {E : Context J} {g : J → I}
  {P x : I → Int} {e : I → Edit} {c d : I → Keys} {t u : I → Tape} {m : I → Nat}

structure EditRead (δ : Nat) (D : Context I) (P : I → Int) (e : I → Edit) where
  per : Period δ D P
  ok : ∀ i, (e i).Within (P i)
  read : Fast δ D (fun i => (e i).bytes)

def EditRead.atCtx (v : EditRead δ D P e) (k : Access E D g) :
    EditRead δ E (fun j => P (g j)) (fun j => e (g j)) :=
  ⟨v.per.atCtx k,fun _ => v.ok _,v.read.atCtx k⟩

def EditRead.key (v : EditRead δ D P e) : Word δ D (fun i => (e i).key) :=
  ⟨v.read.left,v.per.square.short (fun i => Int.le_of_lt (v.ok i).1) (fun i => (v.ok i).2.1)⟩

def EditRead.add (v : EditRead δ D P e) : Test δ D (fun i => (e i).add = true) :=
  Fast.bitTest v.read.right.left

def EditRead.val (v : EditRead δ D P e) : Word δ D (fun i => (e i).val) :=
  ⟨v.read.right.right,v.per.short (by simp) (fun i =>
    Int.lt_trans (v.ok i).2.2 (Int.ediv_lt_of_lt_mul (v.per.pos _) (v.ok i).2.1))⟩

def TapeRead.erase (v : TapeRead δ D P t) (w : Word δ D x) :
    TapeRead δ D P (fun i => (t i).erase (x i)) :=
  ⟨v.per,fun i => (v.ok i).erase _,(Fast.set v.table w (Fast.nil _)).eq
    (fun _ => Tape.erase_bytes ..)⟩

def TapeRead.change (v : TapeRead δ D P t) (w : EditRead δ D P e) :
    TapeRead δ D P (fun i => (t i).change (e i)) :=
  ⟨v.per,fun i => (v.ok i).change (w.ok i),
    (Fast.set v.table w.key (w.add.ite (w.val.read.both (Fast.nil _)) (Fast.nil _))).eq
      (fun _ => Tape.change_bytes ..)⟩

def TapeRead.blank (v : Period δ D P) : TapeRead δ D P (fun _ => Tape.blank) :=
  ⟨v,fun _ => Tape.Within.blank _,(Fast.empty D).eq (fun _ => (Keys.empty_table _).symm)⟩

end Machine
end Two

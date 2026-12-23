module

public import Fast.Rounds

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- The two starting parameters and two earlier search results. -/
inductive Seed where
  | height | chunk | prime | count

def seedVal (i : ℕ) (q : Slice) : Seed → ℕ
  | .height => q.h
  | .chunk => q.ell
  | .prime => if 8 < i then q.field.p else q.h
  | .count => if 10 < i then q.field.gates else q.h

def seedReg (i : ℕ) : Seed → ℕ
  | .height => 6
  | .chunk => 7
  | .prime => if 8 < i then 8 else 6
  | .count => if 10 < i then 10 else 6

def seed (i : ℕ) : Scope Slice Seed where
  width q := q.D
  env := seedVal i
  enough q := q.width
  small q k := by
    have hh := q.hs.trans q.s_lt
    cases k with
    | height => exact hh
    | chunk =>
      have h := Nat.le_mul_of_pos_left q.ell q.hp
      have e := h.trans (q.a_le_L.trans q.L_le_W)
      exact q.word_lt (by change q.ell ≤ _; omega)
    | prime => rw [seedVal]; split <;> first | exact q.field.p_lt | exact hh
    | count => rw [seedVal]; split <;> first | exact q.field.g_small | exact hh

def params (i : ℕ) : View (seed i) id :=
  ⟨fun _ => rfl,Form.arg (seed i) Seed.height,Form.arg (seed i) Seed.chunk⟩

def fieldParams (i : ℕ) (hi : 8 < i) : FieldView (seed i) Slice.field :=
  ⟨params i,(Form.arg (seed i) Seed.prime).eq (fun _ => ite_eq_left hi)⟩

structure Slot where
  i : ℕ
  spec : Slice → ℕ
  form : Form (seed i) spec

def slot (i : ℕ) {f : Slice → ℕ} (v : Form (seed i) f) : Slot := ⟨i,f,v⟩

def radixL : Form (seed 18) (fun q => q.R) :=
  (params 18).L.pow (fun t => by
    change t.L<t.D; unfold Slice.D; have := t.L_le_W; have := t.Wp; omega)

def base : Form (seed 19) (fun q => q.base) :=
  (params 19).d.pow (fun t => by
    change t.d<t.D; unfold Slice.d Slice.D; have := t.h_le_W; have := t.Wp; omega)

def slots : List Slot :=
  [slot 8 (params 8).findPrime,slot 9 (fieldParams 9 (by decide)).normal,
   slot 10 (fieldParams 10 (by decide)).gates,
   slot 11 ((fieldParams 11 (by decide)).program (Form.arg (seed 11) Seed.count)),
   slot 12 (params 12).s,slot 13 (params 13).B,slot 14 (params 14).M,
   slot 15 (params 15).piece,slot 16 (params 16).L,slot 17 (params 17).W,
   slot 18 radixL,slot 19 base,slot 20 (params 20).tw,slot 21 (params 21).d]

def assigned (q : Slice) (r : Tape) : List Slot → Tape
  | [] => r
  | z::vs => assigned q (put r z.i (z.spec q)) vs

def install (p : Code) : List Slot → Code
  | [] => p
  | z::vs => z.form.term.compile 22 (seedReg z.i) ▷ .bind z.i tmp (install p vs)

def Valid (l : List Slot) := ∀ z ∈ l, 7 < z.i ∧ z.form.term.depth ≤ 512

set_option maxRecDepth 4096 in
theorem slots_good : Valid slots := by
  simp only [Valid,slots,List.forall_mem_cons,List.not_mem_nil,false_implies,slot]
  repeat' first | apply And.intro | decide
  exact fun _ => trivial

theorem Seed.all (p : Seed → Prop) :
    (∀ i, p i) ↔ p .height ∧ p .chunk ∧ p .prime ∧ p .count :=
  ⟨fun h => ⟨h _,h _,h _,h _⟩,fun h i => by cases i <;> simp [h]⟩

def Provided (q : Slice) (r : Tape) : List Slot → Prop
  | [] => True
  | z::vs => (∀ s, r (seedReg z.i s) = seedVal z.i q s) ∧
    Provided q (put r z.i (z.spec q)) vs

structure Preset (a : Inv.Scale) (q : Slice) (r : Tape) : Prop where
  k : r 1=a.K
  n : r 3=a.N
  size : r 4=q.D
  cap : r 5=q.U
  height : r 6=q.h
  chunk : r 7=q.ell

variable {a : Inv.Scale} {q : Slice} {r : Tape}

theorem Preset.provides (hr : Preset a q r) : Provided q r slots := by
  simp +decide [Provided,slots,slot,Seed.all,seedVal,seedReg,hr.height,hr.chunk]

theorem Preset.setup (hr : Preset a q r) : Setup a q.field (assigned q r slots) := by
  simp only [slots,assigned,slot,id_eq]
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [hr.k,hr.n,hr.size,hr.cap,hr.height,hr.chunk] <;> rfl

end Fast.Tab

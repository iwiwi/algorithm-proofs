module

public import Diameter.StringUpdate
public import Diameter.LexSearch
public import Diameter.Tables

@[expose] public section

/-!
# Building and reading a sequence of translated strings

Keep a root at every edit, including edits inside a group. Reading the
root at the last edit of each group then costs one array access. The
abstract sequence of values is a prefix sum, used only for correctness.
-/

namespace Diameter.Rope

def history (h : Nat) (b : Book) (x : Rope) : List Edit → Meter (Book × List Rope)
  | [] => ⟨(b,[x]),1⟩
  | e::es =>
    let step := edit e h 0 b x
    let r := history h step.out.1 step.out.2 es
    ⟨(r.out.1,x::r.out.2),step.work+r.work+1⟩

def change (es : List Edit) (j i : Nat) : Int :=
  ((es.take j).map (fun e => e.inc i)).sum

@[simp] theorem change_zero (es : List Edit) (i : Nat) : change es 0 i = 0 := by
  simp [change]

@[simp] theorem change_succ (e : Edit) (es : List Edit) (j i : Nat) :
    change (e::es) (j+1) i = e.inc i + change es j i := by simp [change]

structure Trace (b : Book) (h : Nat) (x : Rope) (es : List Edit) (out : Book × List Rope) :
    Prop where
  sound : out.1.Sound
  retains : b.Extends out.1
  count : out.1.size ≤ b.size+(1+4*h)*es.length
  length : out.2.length = es.length+1
  version : ∀ j, j ≤ es.length → ∃ y, out.2[j]? = some y ∧ Ok out.1 h y ∧
    ∀ i, i < 2^h → y.val 0 h i = x.val 0 h i + change es j i

variable {b : Book} {h cap m : Nat} {x : Rope} {es : List Edit}

theorem history_spec (snd : b.Sound) (ok : Ok b h x) (es : List Edit) :
    Trace b h x es (history h b x es).out := by
  induction es generalizing b x with
  | nil =>
    refine ⟨snd,.refl _,by simp [history],rfl,?_⟩
    intro j le
    have : j = 0 := by simpa using le
    subst j
    exact ⟨x,rfl,ok,by simp⟩
  | cons e es ih =>
    obtain ⟨v,size⟩ := edit_ok snd ok e 0
    have r := ih v.sound v.good
    have lim := r.count
    have ct := nodes_le e 0 h
    simp only [history]
    refine ⟨r.sound,v.extendsBook.trans r.retains,?_,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]; dsimp only; omega
    · simp [r.length]
    intro j le
    cases j with
    | zero =>
      exact ⟨x,rfl,ok.extend (v.extendsBook.trans r.retains),by simp⟩
    | succ j =>
      obtain ⟨y,id,vy,vals⟩ := r.version j (by simp at le; exact le)
      refine ⟨y,id,vy,?_⟩
      intro i hi
      rw [vals i hi,edit_val ok e (Nat.zero_le _) (by omega),change_succ]
      omega

def rowFee (cap m h : Nat) := (joinCost cap m+1)*(1+4*h)+1

theorem history_work (snd : b.Sound) (ok : Ok b h x)
    (room : b.size+(1+4*h)*es.length ≤ cap)
    (small : ∀ j, j ≤ es.length → ∀ i, i < 2^h →
      (x.val 0 h i + change es j i).natAbs ≤ m) :
    (history h b x es).work ≤ 1+rowFee cap m h * es.length := by
  induction es generalizing b x with
  | nil => simp [history]
  | cons e es ih =>
    obtain ⟨v,size⟩ := edit_ok snd ok e 0
    have ct := nodes_le e 0 h
    rw [List.length_cons,Nat.mul_succ] at room
    have remaining (j : Nat) (le : j ≤ es.length) (i : Nat) (lt : i < 2^h) :
        ((edit e h 0 b x).out.2.val 0 h i + change es j i).natAbs ≤ m := by
      have s := small (j+1) (by simpa using le) i lt
      rw [change_succ] at s
      rw [edit_val ok e (Nat.zero_le _) (by omega), Int.add_assoc]
      exact s
    have bound : Small (edit e h 0 b x).out.2 0 h m := by
      intro i _ hi
      simpa using remaining 0 (Nat.zero_le _) i (by omega)
    have first := edit_work snd ok e (cap:=cap) (by omega) bound
    have rest := ih v.sound v.good (by omega) remaining
    have upper := Nat.le_trans first (Nat.mul_le_mul_left (joinCost cap m+1) ct)
    simp only [history,List.length_cons]
    rw [Nat.mul_succ]
    unfold rowFee at *
    omega

def collect (h : Nat) (es : List Edit) : Meter (Book × Array Rope) :=
  let x := zero Book.empty h
  let z := history h x.out.1 x.out.2 es
  ⟨(z.out.1,z.out.2.toArray),x.work+z.work+z.out.2.length+1⟩

def capacity (h count : Nat) := h+(1+4*h)*count

theorem collect_spec (h : Nat) (es : List Edit) :
    let z := (collect h es).out
    z.1.Sound ∧ z.1.size ≤ capacity h es.length ∧ z.2.size = es.length+1 ∧
      ∀ j, j ≤ es.length →
      Ok z.1 h (Meter.read z.2 j).out ∧
      ∀ i, i < 2^h → (Meter.read z.2 j).out.val 0 h i = change es j i := by
  obtain ⟨p,size⟩ := zero_ok Book.initial h
  have r := history_spec p.sound p.good es
  have s := r.count
  change (zero Book.empty h).out.1.size ≤ 0+h at size
  refine ⟨r.sound,by simp only [collect,capacity]; omega,
    by simp only [collect, List.size_toArray,r.length],?_⟩
  intro j le
  obtain ⟨y,id,ok,vals⟩ := r.version j le
  simp only [collect,Meter.read, List.getElem?_toArray,id,Option.getD_some]
  exact ⟨ok,fun i hi => by rw [vals i hi,zero_val,Int.zero_add]⟩

def collectFee (h count m : Nat) :=
  let cap := capacity h count
  4 + (joinCost cap m+1)*h + (rowFee cap m h+1)*count

theorem collect_work (small : ∀ j, j ≤ es.length → ∀ i, i < 2^h →
      (change es j i).natAbs ≤ m) :
    (collect h es).work ≤ collectFee h es.length m := by
  obtain ⟨p,size⟩ := zero_ok Book.initial h
  have r := history_spec p.sound p.good es
  change (zero Book.empty h).out.1.size ≤ 0+h at size
  let cap := capacity h es.length
  have space : (zero Book.empty h).out.1.size + (1+4*h)*es.length ≤ cap := by
    unfold cap capacity; omega
  have z := zero_work Book.initial (h:=h) (cap:=cap)
    (by unfold cap capacity; change 0+h ≤ _; omega) m
  have cost := history_work p.sound p.good (es:=es) space
    (m:=m) (by simpa only [zero_val,Int.zero_add] using small)
  dsimp only [collect,collectFee]
  rw [r.length,Nat.add_mul (rowFee ..) 1,Nat.one_mul]
  unfold cap at cost z
  omega

end Diameter.Rope

module

public import Shellsort.Parallel
public import Shellsort.Codes

/-!
# Checking intervals of tables simultaneously

At the first differing digit of the endpoints, every remaining optional
pass must leave the example unchanged. Among these free digits at most
one digit of the left endpoint is set. The cost credited for that digit
is the minimum cost of its pass. This charge can also be met by any
smaller gap. The users of this file need only the theorem check_sound.
-/

@[expose] public section
namespace Shellsort.Sweep
open Planes Codes Parallel

structure State where
  row : Row
  marks : Word
  seen : Nat
  bad : Nat

def extend (d h a v : Nat) (s : State) : State :=
  let p := passAll d s.row h
  let free := a &&& v
  let fixed := cut a v
  let error := (v &&& changed p.1 s.row) ||| (free &&& s.seen)
  ⟨selectRow a p.1 s.row,
    (p.2.map fun q => q &&& fixed) ++ List.replicate (48-h) free ++ s.marks,
    s.seen ||| a,s.bad ||| error⟩

def sweep (d : Nat) (xs : Row) : Word → Word → Nat → Nat → State
  | a::as',c::cs,h,z =>
    let v := z ||| (a ^^^ c)
    extend d h a v (sweep d xs as' cs (h+1) v)
  | _,_,_,_ => ⟨xs,[],0,0⟩

def mask (i : Nat) (ls : Word) := val i ls.reverse

theorem val_snoc (i : Nat) (xs : Word) (a : Nat) :
    val i (xs ++ [a]) = val i xs + 2^xs.length * (bit i a).toNat := by
  induction xs with
  | nil => simp [val]
  | cons x xs ih =>
    rw [List.cons_append,val,ih,val,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    cases bit i a <;> simp <;> omega

theorem mask_head (i a : Nat) (ls : Word) :
    mask i (a::ls) = high ls.length (bit i a) (mask i ls) := by
  simp only [mask,List.reverse_cons,val_snoc,List.length_reverse]
  cases bit i a <;> simp [high,Nat.add_comm]

theorem mask_lt (i : Nat) (ls : Word) : mask i ls < 2^ls.length := by
  simpa [mask] using val_lt i ls.reverse

structure Good (i k h l r z : Nat) (xs : Row) (s : State) : Prop where
  none : bit i s.seen = false → pop i s.marks = 0
  ok : Bound k h l r (bit i z) (readRow i xs) (readRow i s.row) (pop i s.marks)

theorem extend_sound {i d h k l r z : Nat} {xs : Row} {s : State}
    (hd : bit i d = true) (hp : 0 < h) (hk : h+(k+1) = 48) (hx : xs.length = 48)
    (hr : r < 2^k) (a c : Nat)
    (prev : Good i k (h+1) l r (z ||| (a ^^^ c)) xs s)
    (hb : bit i (extend d h a (z ||| (a ^^^ c)) s).bad = false) :
    Good i (k+1) h (high k (bit i a) l) (high k (bit i c) r)
      z xs (extend d h a (z ||| (a ^^^ c)) s) := by
  let v := z ||| (a ^^^ c)
  let p := passAll d s.row h
  have hrw : p.1.length = s.row.length := passAll_length _ _ _
  have hn : (readRow i xs).length = h + (k+1) := by simp [readRow,hx,hk]
  have hb' : bit i s.bad = false ∧
      (bit i v = true → bit i (changed p.1 s.row) = false) ∧
      (bit i v = true → bit i a = true → bit i s.seen = false) := by
    change bit i (s.bad ||| ((v &&& changed p.1 s.row) ||| ((a &&& v) &&& s.seen))) = false at hb
    simp only [bit_and,bit_or] at hb
    grind
  have hpass : (readRow i p.1,pop i p.2) = pass (readRow i s.row) h :=
    passAll_read _ _ hd _ _
  have hy : readRow i p.1 = (pass (readRow i s.row) h).1 := congrArg Prod.fst hpass
  have hc : pop i p.2 = (pass (readRow i s.row) h).2 := congrArg Prod.snd hpass
  have hn' : 48-h = k+1 := by omega
  constructor
  · intro he
    change bit i (s.seen ||| a) = false at he
    simp at he
    simp [extend,he,prev.none he.1]
  · change Bound _ _ _ _ _ _
      (readRow i (selectRow a p.1 s.row))
      (pop i ((p.2.map (fun q => q &&& cut a v)) ++ List.replicate (48-h) (a &&& v) ++ s.marks))
    rw [read_selectRow _ _ _ _ hrw,pop_append,pop_append,pop_mask,pop_replicate,
      bit_and,bit_cut,hc,hy,hn']
    have hold : Bound k (h+1) l r (bit i v) _ _ _ := prev.ok
    cases hv : bit i v with
    | true =>
      rw [hv] at hold
      have he := hy.symm.trans (same_row (hb'.2.1 hv) hrw)
      have hsw := swing (a:=bit i a) (c:=bit i c) (wide:=bit i z) hp hn hold he
        (fun ha => prev.none (hb'.2.2 hv ha))
      simpa [he,Nat.add_comm] using hsw
    | false =>
      rw [hv] at hold
      have he : bit i z = false ∧ bit i a = bit i c := by
        simp [v] at hv
        exact hv
      rw [he.1,←he.2]
      cases bit i a
      · simpa [high] using Codes.skip hr hold
      · simpa [high,Nat.add_comm] using Codes.take hp hold

theorem sweep_sound (i d : Nat) (hd : bit i d = true) (xs : Row) (hx : xs.length = 48)
    (ls rs : Word) (h z : Nat) (hp : 0 < h) (hk : h+ls.length = 48)
    (he : ls.length = rs.length) (hb : bit i (sweep d xs ls rs h z).bad = false) :
    Good i ls.length h (mask i ls) (mask i rs) z xs (sweep d xs ls rs h z) := by
  induction ls generalizing rs h z with
  | nil =>
    cases rs with
    | nil => exact ⟨fun _ => rfl,base _ _ _⟩
    | cons => contradiction
  | cons a ls ih =>
    cases rs with
    | nil => contradiction
    | cons c rs =>
      have hel := Nat.succ.inj he
      let v := z ||| (a ^^^ c)
      have hb' : bit i (sweep d xs ls rs (h+1) v).bad = false := by
        rw [sweep] at hb
        change bit i ((sweep d xs ls rs (h+1) v).bad ||| _) = false at hb
        exact (Bool.or_eq_false_iff.mp (by rwa [bit_or] at hb)).1
      rw [mask_head,mask_head,←hel]
      exact extend_sound hd hp hk hx (by rw [hel]; exact mask_lt _ _) a c
        (ih rs _ v (by omega) (by rw [List.length_cons] at hk; omega) hel hb') hb

def fixedKey (d n : Nat) : Key :=
  let z := fun k => if n/(2^k)%2 = 1 then d else 0
  ⟨z 0,z 1,z 2,z 3,z 4,z 5⟩

def ranks (d : Nat) : Row := (List.range 48).map (fixedKey d)

theorem ranks_length (d : Nat) : (ranks d).length = 48 := by simp [ranks]

theorem ranks_read (i d : Nat) (hd : bit i d = true) :
    readRow i (ranks d) = List.range 48 := by
  simp only [readRow,ranks,List.map_map]
  conv => rhs; rw [← List.map_id (List.range 48)]
  apply List.map_congr_left
  intro x hx
  have hh := const_val 6 d x hd (by have := List.mem_range.mp hx; omega)
  change val i (fixedKey d x).cols = x
  have he : (fixedKey d x).cols = constant 6 d x := by
    simp [fixedKey, Key.cols,constant,Nat.div_div_eq_div_mul]
  exact he ▸ hh

/-- All columns of failure bits, combined. A zero after masking certifies
every lane in the given batch. The last gap is mandatory. -/
def errors (d : Nat) (xs : Row) (ls : Word) : Nat :=
  let s := sweep d xs ls.reverse (nextTop ls d).reverse 2 0
  let p := passAll d s.row 1
  let ok := gt (tally 12 (p.2 ++ s.marks)) (constant 12 d 418) 0
  s.bad ||| changed p.1 (ranks d) ||| cut d ok

theorem lane {i d : Nat} {xs : Row} {ls : Word} (hd : bit i d = true)
    (hx : xs.length = 48) (hl : ls.length = 46) (hb : bit i (errors d xs ls) = false)
    (m : Nat) (hm : m < 2^46) (hlo : val i ls ≤ m)
    (hhi : m < val (i+1) ls ∨ val (i+1) ls = 0) :
    ∃ x, Input 48 x ∧ 419 ≤ cost x (gaps 46 2 m ++ [1]) := by
  let s := sweep d xs ls.reverse (nextTop ls d).reverse 2 0
  let p := passAll d s.row 1
  let q := gt (tally 12 (p.2 ++ s.marks)) (constant 12 d 418) 0
  have hb' : bit i s.bad = false ∧ bit i (changed p.1 (ranks d)) = false ∧ bit i q = true := by
    change bit i (s.bad ||| changed p.1 (ranks d) ||| cut d q) = false at hb
    simp [hd] at hb
    exact ⟨hb.1.1,hb.1.2,hb.2⟩
  have ht := (sweep_sound _ _ hd xs hx ls.reverse (nextTop ls d).reverse 2 0
    (by decide) (by simp [hl]) (by simp [nextTop_length]) hb'.1).ok
  have hbnd : Bound 46 2 (val i ls) (val i (nextTop ls d)) false
      (readRow i xs) (readRow i s.row) (pop i s.marks) := by
    simpa only [s,mask, List.reverse_reverse,List.length_reverse,hl,bit_zero] using ht
  have hp : (readRow i p.1,pop i p.2) = pass (readRow i s.row) 1 :=
    passAll_read _ _ hd _ _
  have hu : p.1.length = (ranks d).length := by
    have hf := hbnd.perm.length_eq
    simp only [readRow,List.length_map] at hf
    simp [p,ranks_length,hf,hx]
  have hperm : (readRow i p.1).Perm (readRow i s.row) := by
    have he : readRow i p.1 = (pass (readRow i s.row) 1).1 := congrArg Prod.fst hp
    rw [he]
    exact pass_perm _ (by decide)
  rw [same_row hb'.2.1 hu, ranks_read _ _ hd] at hperm
  refine ⟨readRow i xs,(hperm.trans hbnd.perm).symm,?_⟩
  have ub : m ≤ val i (nextTop ls d) := by
    have he := nextTop_val i ls d
    rw [hd,hl] at he
    by_cases hu : val (i+1) ls = 0 <;> simp [hu] at he <;> omega
  have hh := hbnd.hit m hm hlo (.inl ub) [1]
  have hgt := (gt_true i 0 (tally 12 (p.2 ++ s.marks))
    (constant 12 d 418) (by simp)).mp hb'.2.2
  rw [const_val 12 d 418 hd (by decide),bit_zero] at hgt
  have hc : cost (readRow i s.row) [1] = pop i p.2 := by
    have he : pop i p.2 = (pass (readRow i s.row) 1).2 := congrArg Prod.snd hp
    simp [cost,he]
  rw [hc] at hh
  have hs := tally_le 12 i (p.2 ++ s.marks)
  rw [pop_append] at hs
  simp at hgt
  omega

/-- The extra lane contains only the next lower endpoint. A zero there
means the bound 2^46. Requiring coverage needs no assumption that the
intermediate endpoints are sorted. -/
def check (w lo hi : Nat) (xs : Row) (ls : Word) : Bool :=
  let d := 2^w-1
  decide (xs.length = 48) && decide (ls.length = 46) &&
  decide (val 0 ls = lo) && (decide (val w ls = hi) || decide (val w ls = 0)) &&
  decide (errors d xs ls &&& d = 0)

theorem check_sound (w lo hi : Nat) (xs : Row) (ls : Word)
    (hw : 0 < w) (h : check w lo hi xs ls = true) : Covered lo hi := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hx,hl⟩,hs⟩,he⟩,hb⟩ := h
  intro m hm hmlo hmhi
  have cross (k : Nat) (hn : val 0 ls ≤ m) (hk : 0 < k)
      (ht : m < val k ls ∨ val k ls = 0) :
      ∃ i < k, val i ls ≤ m ∧ (m < val (i+1) ls ∨ val (i+1) ls = 0) := by
    induction k with
    | zero => contradiction
    | succ k ih =>
      by_cases hu : val k ls ≤ m
      · exact ⟨k, Nat.lt_succ_self _, hu, ht⟩
      · obtain ⟨i,hi,ha⟩ := ih (by cases k <;> simp_all) (.inl (by omega))
        exact ⟨i,by omega,ha⟩
  obtain ⟨i,hi,hm₁,hm₂⟩ := cross w (by omega) hw (by omega)
  have hd := bit_mask hi
  have ht := congrArg (bit i) hb
  rw [bit_and,hd,Bool.and_true,bit_zero] at ht
  exact lane hd hx hl ht m hm hm₁ hm₂

end Shellsort.Sweep

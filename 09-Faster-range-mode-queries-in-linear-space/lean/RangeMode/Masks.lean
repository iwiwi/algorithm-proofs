module

public import RangeMode.Packet

@[expose] public section

/-! Expand the tensor product of the two repair terms. The storage
choice is fixed by the mask, independently of the requested row. -/
namespace RangeMode.Packet
open Tensor Thin Digits

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (masks k).map (false :: ·) ++ (masks k).map (true :: ·)

theorem num_masks (k : Nat) : (masks k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [masks,ih,Nat.pow_succ,Nat.mul_two]

theorem mask_len {a : List Bool} {k : Nat} (h : a ∈ masks k) : a.length = k := by
  induction k generalizing a with
  | zero => simp [masks] at h; subst a; rfl
  | succ k ih =>
    simp only [masks,List.mem_append,List.mem_map] at h
    rcases h with ⟨a,h,rfl⟩ | ⟨a,h,rfl⟩ <;> simp [ih h]

def weight : List Bool → Nat
  | [] => 0
  | false :: cs => weight cs
  | true :: cs => weight cs + 1

def sumL {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + sumL l f

theorem sumL_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a = g a) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumL,sumL,h a (by simp),ih (fun b hb => h b (by simp [hb]))]

theorem sumL_append {α : Type} (l r : List α) (f : α → Int) :
    sumL (l ++ r) f = sumL l f + sumL r f := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => rw [List.cons_append,sumL,sumL,ih,Int.add_assoc]

theorem sumL_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumL (l.map g) f = sumL l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,sumL,sumL,ih]

namespace Base

def labels (b : Base) (us : List Nat) := ∀ u ∈ us, u ≤ b.m

def choose (b : Base) (u : Nat) (c : Bool) :=
  if c then b.codedRow u else b.direct u

def stage (b : Base) (store : Bool) (u : Nat) (c : Bool) : Stage :=
  if c then
    if store then ⟨b.parity,b.codeAddr u,eye b.Z,b.codedRow u⟩
    else ⟨eye b.raw,id,b.codedRow u,b.codedRow u⟩
  else ⟨eye b.raw,b.rowAddr u,b.repair u,b.direct u⟩

theorem stage_fits {b : Base} {u : Nat} (hu : u ≤ b.m) (store c : Bool) :
    Fits (b.stage store u c) := by
  cases c with
  | false =>
    exact ⟨eye_ok b.raw_pos,repair_ok hu,direct_ok hu,rfl,rfl,
      fun _ hi => row_safe hu hi,fun _ _ _ => rfl⟩
  | true =>
    cases store with
    | false =>
      exact ⟨eye_ok b.raw_pos,codedRow_ok hu,codedRow_ok hu,rfl,rfl,
        fun _ hi => hi,fun _ _ _ => rfl⟩
    | true =>
      exact ⟨b.parity_ok,eye_ok b.Z_pos,codedRow_ok hu,rfl,rfl,
        fun _ hi => code_safe hu hi,fun _ _ _ => rfl⟩

def storage (b : Base) (store : Bool) (cs : List Bool) :=
  cs.map fun c => if c && store then b.parity else eye b.raw

def stages (b : Base) (store : Bool) (us : List Nat) (cs : List Bool) :=
  List.zipWith (b.stage store) us cs

def terms (b : Base) (us : List Nat) (cs : List Bool) := List.zipWith b.choose us cs

theorem stage_lists (b : Base) {us : List Nat} {cs : List Bool} (e : cs.length = us.length)
    (store : Bool) :
    prep (b.stages store us cs) = b.storage store cs ∧
    goal (b.stages store us cs) = b.terms us cs := by
  induction us generalizing cs with
  | nil => cases cs <;> simp_all [prep,goal,stages,terms,storage]
  | cons u us ih =>
    cases cs with
    | nil => simp at e
    | cons c cs =>
      have ht := ih (cs := cs) (by simpa using e)
      change (b.stage store u c).prep :: prep (b.stages store us cs) =
        (if c && store then b.parity else eye b.raw) :: b.storage store cs ∧
        (b.stage store u c).goal :: goal (b.stages store us cs) =
        b.choose u c :: b.terms us cs
      rw [ht.1,ht.2]
      cases store <;> cases c <;> exact ⟨rfl,rfl⟩

theorem stages_sound {b : Base} {us : List Nat} (h : b.labels us) (store : Bool)
    (cs : List Bool) : Sound (b.stages store us cs) := by
  induction us generalizing cs with
  | nil => simp [Sound,stages]
  | cons u us ih =>
    cases cs with
    | nil => simp [Sound,stages]
    | cons c cs => exact sound_cons.mpr ⟨stage_fits (h u (by simp)) _ _,
        ih (fun a ha => h a (by simp [ha])) cs⟩

theorem term_good {b : Base} {us : List Nat} (h : b.labels us) {cs : List Bool}
    (e : cs.length = us.length) : Good (b.terms us cs) := by
  rw [← (b.stage_lists e false).2]
  exact (sound_parts (stages_sound h _ _)).2.2

theorem term_dims (b : Base) {us : List Nat} {cs : List Bool} (e : cs.length = us.length) :
    src (b.terms us cs) = b.raw^us.length ∧ dst (b.terms us cs) = b.Z^us.length := by
  induction us generalizing cs with
  | nil => cases cs <;> simp_all [terms,src,dst]
  | cons u us ih =>
    cases cs with
    | nil => simp at e
    | cons c cs =>
      obtain ⟨ha,hb⟩ := ih (cs := cs) (by simpa using e)
      change (b.choose u c).src * src (b.terms us cs) = _ ∧
        (b.choose u c).dst * dst (b.terms us cs) = _
      rw [ha,hb,List.length_cons,Nat.pow_succ',Nat.pow_succ']
      cases c <;> exact ⟨rfl,rfl⟩

theorem target_dims (b : Base) (us : List Nat) :
    src (us.map b.target) = b.raw^us.length ∧ dst (us.map b.target) = b.Z^us.length := by
  induction us with
  | nil => simp [src,dst]
  | cons u us ih =>
    rw [List.map_cons,src,dst,ih.1,ih.2,List.length_cons,Nat.pow_succ',Nat.pow_succ']
    exact ⟨rfl,rfl⟩

theorem targets_good {b : Base} {us : List Nat} (h : b.labels us) :
    Good (us.map b.target) := by
  intro l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact target_ok (h u hu)

theorem push_uniform {l : Axis} {ls : List Axis} {p q a z : Nat} (hl : OK l)
    (h : Good ls) (hs : src ls = p) (hd : dst ls = q)
    (ha : a < l.dst) (hz : z < q) (x : VectorI) :
    run (l :: ls) x (pair q a z) =
      run ls (fun j => l.op (fun i => x (pair p i j)) a) z := by
  subst p; subst q; exact push hl h ha x z hz

theorem expansion {b : Base} {us : List Nat} (h : b.labels us) (x : VectorI) {z : Nat}
    (hz : z < b.Z^us.length) :
    sumL (masks us.length) (fun cs => run (b.terms us cs) x z) =
      run (us.map b.target) x z := by
  induction us generalizing x z with
  | nil => simp [masks,sumL,terms,run]
  | cons u us ih =>
    have hu := h u (by simp)
    have ht : b.labels us := fun v hv => h v (by simp [hv])
    let D := b.Z^us.length
    let A := b.raw^us.length
    let a := z / D
    let j := z % D
    have hp : 0 < D := Nat.pow_pos b.Z_pos
    have ha : a < b.Z := (Nat.div_lt_iff_lt_mul hp).mpr
      (by rw [List.length_cons,Nat.pow_succ'] at hz; exact hz)
    have hj : j < D := Nat.mod_lt _ hp
    have ep : z = pair D a j := (Rule.pair_eta D z).symm
    let X : Matrix := fun i k => x (pair A i k)
    let y := fun (l : Axis) k => l.op (fun i => X i k) a
    have one : ∀ c, sumL (masks us.length) (fun cs =>
        run (b.terms (u::us) (c::cs)) x (pair D a j)) =
        run (us.map b.target) (y (b.choose u c)) j := by
      intro c
      rw [← ih ht _ hj]
      apply sumL_congr
      intro cs hm
      have e := mask_len hm
      have hch : OK (b.choose u c) := by
        cases c
        · exact direct_ok hu
        · exact codedRow_ok hu
      have hc : a < (b.choose u c).dst := by cases c <;> exact ha
      exact push_uniform hch (term_good ht e) (b.term_dims e).1 (b.term_dims e).2 hc hj x
    rw [ep,List.length_cons,masks,sumL_append,sumL_map,sumL_map,one,one,List.map_cons]
    rw [push_uniform (target_ok hu) (targets_good ht) (b.target_dims us).1
      (b.target_dims us).2 ha hj]
    have hf := run_form (targets_good ht) (z := j) (by rw [(b.target_dims us).2]; exact hj)
    have es := hf.2 1 (y (b.direct u)) (y (b.codedRow u))
    simp only [Int.one_mul] at es
    change run (us.map b.target) (y (b.direct u)) j +
      run (us.map b.target) (y (b.codedRow u)) j = _
    rw [← es]
    exact hf.1 _ _ (fun _ _ => repair_identity hu ha _)

end Base
end RangeMode.Packet

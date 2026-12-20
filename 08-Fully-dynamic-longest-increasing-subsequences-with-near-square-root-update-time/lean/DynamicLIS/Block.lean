module

public import DynamicLIS.Repath
public import DynamicLIS.Feed

@[expose] public section

/-! A block with charged persistent jumps. One external ordered-set
instruction costs H = h + 1 in this model. An alphabet/axis/replay step
gets H credits, including the blank tree's midpoint and split. The
instruction counts here are replaced by explicit machine runs later. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

open Jumps

structure Block (α : Type) where
  word : List α
  keys : List α
  axis : STree α
  tree : Bundle α
  out : List α
  deriving Repr

structure OK (h : Nat) (t : List α) (b : Block α) : Prop where
  short : b.word.length < 2^h
  alphabetEq : b.keys = (alphabet b.word).val
  axis_keys : b.axis.keys = b.keys
  axis_depth : b.axis.depth ≤ h
  keys : b.tree.keys = b.keys
  depth : b.tree.depth ≤ h
  valid : Ready b.axis b.word t b.tree
  out : b.out = run t b.word

theorem OK.cover {h : Nat} {b : Block α} {t : List α} (hb : OK h t b) :
    b.word ⊆ b.keys := by
  rw [hb.alphabetEq]
  exact fun _ ha => alphabet_mem.mpr ha

theorem OK.fit {h : Nat} {b : Block α} {t : List α} (hb : OK h t b) : Fits h b.keys := by
  rw [hb.alphabetEq]
  exact ⟨alphabet_sorted _,Nat.lt_of_le_of_lt (alphabet_bound _) hb.short⟩

def makeBlock (h : Nat) (t w : List α) : Paid (Block α) :=
  let k := alphabet w
  let s := blank h k.val
  let a := precompute s.val w
  let r := assemble (h+1) s.val (zeros s.val) t a.val s.val
  let o := feed t w
  ⟨⟨w,k.val,s.val,r.val,o.val⟩,(h+1)*(k.work+s.work+o.work+1) + a.work + r.work⟩

@[simp] theorem makeBlock_word (h : Nat) (t w : List α) :
    (makeBlock h t w).val.word = w := rfl
@[simp] theorem makeBlock_out (h : Nat) (t w : List α) :
    (makeBlock h t w).val.out = run t w := feed_val t w

def blockRate (h : Nat) := (h+1)*4 + rate h h + perNode (h+1) h * 2 + 6

theorem block_spec {h : Nat} (t : List α) {w : List α} (hn : w.length < 2^h) :
    OK h t (makeBlock h t w).val ∧
    (makeBlock h t w).work ≤ blockRate h * (w.length + 1) := by
  let k := alphabet w
  let s := blank h k.val
  let a := precompute s.val w
  let r := assemble (h+1) s.val (zeros s.val) t a.val s.val
  have hk : k.val.length ≤ w.length := alphabet_bound w
  have hs : BlankOK h k.val s := blank_ok (alphabet_sorted w) (Nat.le_trans hk (Nat.le_of_lt hn))
  have hw : w ⊆ s.val.keys := by rw [hs.keys]; exact fun _ hm => alphabet_mem.mpr hm
  have hc : s.val.keys ⊆ w := by rw [hs.keys]; exact fun _ hm => alphabet_mem.mp hm
  have ha : Computed s.val w a := precompute_ok hs.static hw
  have he : w ⊆ a.val.keys := by rwa [ha.keys]
  obtain ⟨hr,wr⟩ := assemble_ok (zeros_ok hs.static) hs.static ha.ok ha.depth he hw hc (h+1) t
  have hd := hs.depth
  refine ⟨⟨hn,rfl,hs.keys,hd,(assemble_keys _ _ _ _ _ _).trans hs.keys,?_,hr,
    makeBlock_out _ _ _⟩,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (assemble_depth _ _ _ _ _ _)) hd
  · have hn : s.work ≤ 2*w.length + 1 := by have := hs.bound; omega
    have hn' : s.val.nodes ≤ 2*(w.length + 1) := by rw [hs.count]; omega
    have hwk : k.work = w.length+1 := alphabet_work _
    have h₁ := Nat.mul_le_mul_left (h+1) (show
        k.work+s.work+(feed t w).work+1 ≤ 4*(w.length+1) by rw [feed_work]; omega)
    have hx := Nat.mul_le_mul (Nat.add_le_add_right hd 2) hd
    have hrate : rate s.val.depth s.val.depth ≤ rate h h := by unfold rate; omega
    have hnode : perNode (h+1) s.val.depth ≤ perNode (h+1) h := by
      unfold perNode rebaseRate
      omega
    have h₂ := Nat.mul_le_mul hrate (Nat.le_succ w.length)
    have h₃ := Nat.mul_le_mul hnode hn'
    have wa := ha.work
    change r.work ≤ _ at wr
    change (h+1)*(k.work+s.work+(feed t w).work+1) + a.work + r.work ≤ _
    simp only [Nat.succ_eq_add_one] at h₂
    simp only [blockRate,Nat.add_mul,Nat.mul_assoc] at h₁ ⊢
    omega

theorem makeBlock_ok {h : Nat} (t : List α) {w : List α} (hn : w.length < 2^h) :
    OK h t (makeBlock h t w).val := (block_spec t hn).1

theorem makeBlock_work {h : Nat} (t : List α) {w : List α} (hn : w.length < 2^h) :
    (makeBlock h t w).work ≤ blockRate h * (w.length + 1) := (block_spec t hn).2

/-- The old-set rank and selection/slicing in seek are charged per probe.
A single probe invokes one new-rank query whose own costs are included. -/
def probe (h : Nat) (s : STree α) (u : List α) (v : Bundle α) (y : α) : Paid Nat :=
  let z := rankAt (h+1) s u v y
  ⟨z.val,z.work+2*(h+1)⟩

def pass (h : Nat) (t u : List α) (b : Block α) : Paid (Block α) :=
  let d := locate h t u
  match d.val with
  | none => ⟨b,(h+1)*(d.work+1)⟩
  | some x =>
    let a := repath (h+1) b.axis u x b.tree
    let c := detect h b.out u b.keys (probe h b.axis u a.val)
    ⟨{b with tree := a.val, out := toggle b.out c.val},(h+1)*(d.work+1) + a.work + c.work⟩

@[simp] theorem pass_word (h : Nat) (t u : List α) (b : Block α) :
    (pass h t u b).val.word = b.word := by
  simp only [pass]
  split <;> rfl

def passRate (h : Nat) :=
  (h+1)*(3*(3*h+1)+1+1) + ((rebaseRate (h+1) h+2)*h+1) + (3*((5*h+8)*h+1)+1)

theorem pass_spec {h : Nat} {t u : List α} {b : Block α} (hb : OK h t b)
    (ht : Fits h t) (hu : Fits h u) (ho : Fits h b.out) (hc : Close t u) :
    OK h u (pass h t u b).val ∧ (pass h t u b).work ≤ passRate h := by
  have hd := locate_ok ht hu hc
  have wd := Nat.mul_le_mul_left (h+1) (Nat.add_le_add_right (locate_work h t u) 1)
  simp only [pass]
  split
  · rename_i he
    rw [he] at hd
    have eq : t = u := hd
    subst u
    exact ⟨hb,by dsimp only [passRate]; omega⟩
  · rename_i x he
    rw [he] at hd
    have ha : b.word ⊆ b.axis.keys := by rw [hb.axis_keys]; exact hb.cover
    obtain ⟨hv,wa⟩ := repath_ok hb.valid (show Delta t u x from hd) ha (h+1)
    have hs := repath_shape (h+1) b.axis u x b.tree
    let v := (repath (h+1) b.axis u x b.tree).val
    have hk : b.word ⊆ v.keys := by
      unfold v
      rw [hs.keys,hb.keys]
      exact hb.cover
    have h₁ : Close b.out (run u b.word) := by
      rw [hb.out]
      exact hc.run ht.sorted hu.sorted _
    have h₂ : run u b.word ⊆ u ++ b.keys := by
      intro a ha
      exact List.mem_append.mpr ((mem_run ha).imp_right fun h => hb.cover h)
    have heval : ∀ y, (probe h b.axis u v y).val = rank (run u b.word) (.le y) :=
      hv.rank hu.sorted hk (h+1)
    have h₃ := detect_ok ho hu hb.fit h₁ h₂ heval
    refine ⟨⟨hb.short,hb.alphabetEq,hb.axis_keys,hb.axis_depth,hs.keys.trans hb.keys,
      Nat.le_trans (Nat.le_of_eq hs.depth) hb.depth,hv,
      h₃.apply ho.sorted (run_sorted hu.sorted _)⟩,?_⟩
    have hh := hb.axis_depth
    have hp : ∀ y, (probe h b.axis u v y).work ≤ 5*h+6 := by
      intro y
      have := hv.cost (h+1) y
      simp only [probe,v]
      omega
    have wc := detect_work hp h b.out u b.keys
    have hr := Nat.mul_le_mul (show rebaseRate (h+1) b.axis.depth + 2 ≤
        rebaseRate (h+1) h + 2 by unfold rebaseRate; omega) hb.depth
    have hmax := Nat.le_trans wa (Nat.add_le_add_right hr 1)
    change (detect h b.out u b.keys (probe h b.axis u v)).work ≤
      3*((5*h+8)*h+1)+1 at wc
    exact Nat.add_le_add (Nat.add_le_add wd hmax) wc

theorem pass_ok {h : Nat} {t u : List α} {b : Block α} (hb : OK h t b)
    (ht : Fits h t) (hu : Fits h u) (ho : Fits h b.out) (hc : Close t u) :
    OK h u (pass h t u b).val := (pass_spec hb ht hu ho hc).1

end DynamicLIS

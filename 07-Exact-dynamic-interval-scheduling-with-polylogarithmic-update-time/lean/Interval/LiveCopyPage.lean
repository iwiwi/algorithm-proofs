module

public import Interval.LiveConstruct

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope Retention
variable {τ : Domain}


def say : Tag τ → Action τ
  | none => .clear
  | some v => .paint v

def send (a : Point τ) : Rope τ → Commands τ → Batch τ
  | .run v, tail => ⟨(a,say v)::tail,1,1⟩
  | .node _ _ _ k l r, tail =>
    let z := send k r tail
    let y := send a l z.actions
    ⟨y.actions,y.leaves+z.leaves,1+y.time+z.time⟩

def copyPage (old : Table τ) (base : Rope τ) : Patch τ :=
  if old.full.sample.isSome then compile (newInput base) (send .bot old.mask [])
  else skip τ

variable {X : Times τ} {B a b : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {t base : Rope τ} {M : Picture} {old : Table τ} {i : Point τ}

theorem send_count (t : Rope τ) (i : Point τ) (tail : Commands τ) :
    (send i t tail).leaves = runs t ∧ (send i t tail).time+1 = 2*runs t := by
  induction t generalizing i tail with
  | run => exact ⟨rfl,rfl⟩
  | node _ _ _ k l r il ir =>
    have z := ir k tail
    have y := il i (send k r tail).actions
    simp only [send,runs]
    omega

theorem send_ok (s : Shows X M a b t) (lab : Labels p f A a b M)
    (lo : i.Low X) (e : i.val X = a) (tail : Commands τ) :
    ∃ xs, Spans X p f A (fun _ => none) (fun _ => none) a b xs ∧ xs.length = runs t ∧
      (send i t tail).actions = xs++tail := by
  induction s generalizing i tail with
  | @run a b v ab safe fixed =>
    refine ⟨[(i,say v)],.cons lo e ab ?_ (.nil _),rfl,rfl⟩
    have all (x) (ax : a ≤ x) (xb : x ≤ b-1) :
        Good p f (imageOf p A) x (tagVal X v) := by
      rw [fixed _ ax (by omega)]; exact lab.ok _ ax (by omega)
    cases v
    · exact all
    · exact ⟨safe,all⟩
  | @fork a b k l r key L R _ il ir =>
    obtain ⟨ys,right,ry,ty⟩ := ir (lab.restrict (Nat.le_of_lt L.lt) (Nat.le_refl _)) key rfl tail
    obtain ⟨xs,left,lx,tx⟩ := il (lab.restrict (Nat.le_refl _) (Nat.le_of_lt R.lt)) lo e
      (send k r tail).actions
    refine ⟨_,left.append right,?_,?_⟩
    · rw [List.length_append,lx,ry]; rfl
    · simp only [Rope.fork,send,tx,List.append_assoc]
      rw [ty]

theorem sample_iff (reg : Regular (scan p) B) (h : Full X B p t) :
    t.sample.isSome = true ↔ Retention.high p := by
  have hit := Rope.Shows.sample_ok h
  cases e : t.sample <;> rw [e,Hit] at hit
  case none =>
    have miss := hit 0 (Nat.zero_le _) (Nat.succ_pos _)
    simp only [explicitMap,packed] at miss
    split at miss
    · simp [Retention.high, Nat.not_le.mpr (by assumption : (scan p 0).count < 2)]
    · contradiction
  case some z =>
    obtain ⟨_,x,_,xb,eq⟩ := hit
    rw [explicitMap,packed] at eq
    split at eq
    · contradiction
    have := (reg.count (Nat.zero_le x) (Nat.le_of_lt_succ xb)).1
    exact iff_of_true rfl (by unfold Retention.high; omega)

theorem Sheet.commands (s : Sheet X p f A 0 (B+1) old) (reg : Regular (scan p) B)
    (yes : Retention.high p) {d : Nat} (pos : 0 < d) (le : A.length ≤ d) :
    runs old.mask ≤ 16*min d (outputs B p) := by
  obtain ⟨M,g,valid⟩ := s.mask
  obtain ⟨_,z,hz,eq⟩ := valid.closed reg
  have cap := collect_charge reg hz (Compact.within _ B) (Compact.alternate _ _)
    (Compact.separated _ _) yes pos le
  have lim := g.limit
  change ∀ x, x ≤ B → M x = saturate B p z x at eq
  rw [Compact.cuts_agree eq] at lim
  exact Nat.le_trans lim cap

theorem copyPage_ok (s : Sheet X p f A 0 (B+1) old)
    (ord : Sorted p) (reg : Regular (scan p) B)
    (prev : Regular (scan (baseOf f p)) B)
    (src : Page X (explicitMap (baseOf f p)) 0 (B+1) base) (pos : 0 < A.length) :
    Sheet X p f A 0 (B+1) (copyPage old base).page ∧
    HeapOK B [] p f A (copyPage old base).heap ∧
    (copyPage old base).work = (copyPage old base).heap := by
  simp only [copyPage,sample_iff reg s.full.valid]
  split
  next high =>
    obtain ⟨M,g,valid⟩ := s.mask
    obtain ⟨xs,span,sz,e⟩ := send_ok g.valid valid (i:=.bot) True.intro rfl []
    rw [List.append_nil] at e
    subst xs
    obtain ⟨len,time⟩ := send_count old.mask .bot []
    have positive := runs_pos old.mask
    have le := sz.trans len.symm
    obtain ⟨good,z,bulk,alloc,_⟩ := compile_ok ord (new_source src) span le (by omega)
    refine ⟨good,?_,?_⟩
    · intro d cap
      rw [len] at bulk
      refine ⟨z,.patch bulk (s.commands reg high (by omega) cap) ?_,alloc⟩
      have := base_size prev src
      simp only [Input.size,newInput,cells,blank,runs,widths,Compact.three]
      omega
    · have h := span.median le (by omega) (Nat.le_refl _) []
      rw [List.append_nil] at h
      have := h.2.2
      simp only [compile]
      omega
  next low =>
    exact ⟨blank_ok reg low,fun _ _ => zero_heap _ _ _,rfl⟩

end Interval.Live

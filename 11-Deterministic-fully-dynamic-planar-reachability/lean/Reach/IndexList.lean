module
public import Reach.BitMatch

@[expose] public section

/-! Assign zero-based indices to a list in one pass followed by reversal, checking the largest possible index. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

omit [Store X] in
theorem Split.pre_le (j : Split L) : j.pre.length ≤ (L j.home).length := by
  rw [←j.whole,List.length_append]; omega

theorem Quick.zipIdx (v : Quick Γ L) (small : bounded Γ.size (fun i => (L i).length)) :
    Makes Γ (fun i => (L i).zipIdx) (fun i => (L i).length) := by
  let val (_ : I) (p : List X) := (p.length,p.zipIdx.reverse)
  have k : AccSmall Γ.size L val := by
    obtain ⟨c,t⟩ := v.bound.get
    obtain ⟨d,r⟩ := small.natOut
    apply bounded.pair (f:=fun j : Split L => j.pre.length) (g:=fun j => j.pre.zipIdx.reverse)
    · exact ⟨d,fun j => Nat.lt_of_le_of_lt j.pre_le (r j.home)⟩
    apply bounded.list
    refine ⟨Nat.max c d,?_⟩
    rintro j ⟨x,i⟩ h
    obtain ⟨_,q,e⟩ := List.mem_zipIdx (List.mem_reverse.mp h)
    have m : x ∈ L j.home := j.subs.1 (by rw [e]; exact List.getElem_mem ..)
    refine ⟨(t _ _ m).up (words_mono _ (Nat.le_max_left ..)),?_⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
      (Nat.le_trans (by omega) j.pre_le) (r _)) (words_mono _ (Nat.le_max_right ..))
  have z := quick_scan (val:=val) v k ((constant _ 0).pair (empty _)) (by
    intro J Δ π p x l s e t w
    have h := t.first.succ.pair ((w.pair t.first).cons t.second)
    exact h.congr (by intro j; simp [val,List.zipIdx_append]))
  apply z.second.join
  intro J Δ π s r
  exact (r.reverse.congr (by intro j; simp [val])).relax
    (by intro j; simp [val])

theorem Few.zipIdx (v : Few Γ L) : Few Γ (fun i => (L i).zipIdx) :=
  ⟨(v.read.zipIdx v.count.word).fast v.count,v.count.ofLe (by intro i; simp)⟩

theorem Few.cons (v : Few Γ L) (q : Quick Γ f) : Few Γ (fun i => f i::L i) :=
  ⟨q.cons v.read,Soft.zero_add v.count⟩

theorem Few.subset {U : I → List X} (h : Few Γ L) (k : Quick Γ U)
    (s : ∀ i, (U i).length ≤ (L i).length) : Few Γ U := ⟨k,h.count.ofLe s⟩

omit [Store X] in
theorem sum_bound (w : X → Nat) (L : List X) (B : Nat) (h : ∀ x ∈ L, w x ≤ B) :
    (L.map w).sum ≤ B*L.length := by
  induction L with
  | nil => simp
  | cons x l ih =>
    have a := h x (by simp)
    have b := ih (fun y t => h y (List.mem_cons_of_mem _ t))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]; omega

omit [Store X] [Store Y] in
theorem flat_bound (w : X → List Y) (L : List X) (B : Nat) (h : ∀ x ∈ L, (w x).length ≤ B) :
    (L.flatMap w).length ≤ B*L.length := by
  rw [List.length_flatMap]; exact sum_bound _ _ _ h

omit [Store X] [Store Y] in
theorem flat_eq (L : List X) (f : X → List Y) : (L.map f).flatten = L.flatMap f := by
  induction L <;> simp_all

end Reach.Alg

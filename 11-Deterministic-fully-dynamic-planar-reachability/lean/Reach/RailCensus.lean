module
public import Reach.RailExit

@[expose] public section

/-! A frequency dictionary for the edit journal, including zero for all class keys that were never visited. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}

def census (E : Wave.Arcs) := batch E (fun _ L => L.length)

theorem lookup_census (E : Wave.Arcs) (i : Nat) :
    ((census E).get i).getD 0 = widths E i := by
  by_cases m : i ∈ keys E
  · rw [census,batch_get _ m,Option.getD_some]; rfl
  have e : (group E).bucket i = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun y t => m (mem_keys.mpr ⟨y,bucket_mem.mp t⟩)
  have t : (census E).get i = none := by
    let l := (keys E).map (fun x => (x,widths E x))
    have g (y) : (i,y) ∉ l := by
      intro z; obtain ⟨k,q,h⟩ := List.mem_map.mp z
      have eq : k=i := congrArg Prod.fst h
      exact m (eq ▸ q)
    have u : ∀ (l : Wave.Arcs) (t : Tree Nat), (∀ y, (i,y) ∉ l) →
        (l.foldl Tree.save t).get i = t.get i := by
      intro L t h
      induction L generalizing t with
      | nil => rfl
      | cons a L k =>
        have n : a.1 ≠ i := by
          intro d; exact h a.2 (List.mem_cons.mpr (.inl (Prod.ext d.symm rfl)))
        rw [List.foldl_cons,k _ (fun _ q => h _ (.tail _ q)),Tree.save,Tree.get_set,ite_eq_right n]
    exact (u l .tip g).trans (Tree.tip_get _)
  rw [t,Option.getD_none,widths,e]; rfl

theorem make_census {E : I → Wave.Arcs} (q : Quick Γ E)
    (w : bounded Γ.size (fun x => (E x).length)) :
    Makes Γ (fun i => census (E i)) (fun i => (E i).length) :=
  q.batch (op:=fun _ _ L => L.length)
    (fun _ _ _ p _ _ v => v.length ((p.small w).le (fun _ => bucket_length _)))

namespace Cache
variable (q : Cache Γ S T R a h) (t : Quick Γ k) (l : ∀ x, k x ≤ h x)
include q t l

theorem scans (v : Quick Γ B) :
    Makes Γ (fun i => visits (S i) (T i) (k i) (B i)) (fun i => (B i).length) :=
  v.map (m:=fun i x => (atId (here (S i) (T i) (k i)) x,x))
    (fun _ _ _ p _ y => ((q.get p).group_at (p.get t) (fun _ => l _) y).pair y)

theorem census_of (v : Quick Γ B) (z : bounded Γ.size (fun i => (B i).length)) :
    Makes Γ (fun i => census (visits (S i) (T i) (k i) (B i))) (fun i => (B i).length) := by
  apply (q.scans t l v).join
  intro J Δ π p y
  exact (make_census y ((p.small z).le (by intro; simp [visits_length]))).relax
    (by intro; simp [visits_length])

theorem crowded_at (v : Quick Γ B) (z : bounded Γ.size (fun i => (B i).length)) (d : Quick Γ b) :
    Makes Γ (fun i => crowded (S i) (T i) (k i) (B i) (b i)) (fun i => (B i).length) := by
  apply ((q.scans t l v).pair (q.census_of t l v z)).join
  intro J Δ π p y
  apply (y.first.keys.relax (b:=fun j => (B (π j)).length)
    (by intro; simp [visits_length])).join
  intro K Ω ρ w r
  apply (r.filter (m:=fun j i =>
    decide (b (π (ρ j))+1 ≤ hits (S (π (ρ j))) (T (π (ρ j))) (k (π (ρ j))) i (B (π (ρ j))))) ?_).relax
  · exact fun _ => Nat.le_trans (keys_size _) (Nat.le_of_eq (visits_length ..))
  intro U Ξ σ x e _ a
  have h := ((w.compose e).get y.second).lookup a (constant _ 0)
  exact (((p.compose (w.compose e)).get d).succ.le h).congr (by
    intro; simp only [lookup_census,←hit_width])
end Cache

end
end Reach.Rails

module
public import Reach.RailDeck

@[expose] public section

/-! Building every level of metadata and the lists of large classes in soft linear time. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}
variable {a b c h R : I → Nat} {f : I → Flux.Signal Nat} {D : I → Tree Plan}
  {w : I → Plan} {t : I → Ref}

theorem fast_flagged {t : I → Foil.Row} (q : Quick Γ T) (z : Quick Γ t) :
    Quick Γ (fun i => flagged (T i) (t i)) :=
  (q.lookup z.second.second.second.second.second ((flag Γ false).pair (flag Γ false))).second

theorem make_counts (q : Quick Γ T) (z : Quick Γ N) (v : Quick Γ S)
    (s : bounded Γ.size (fun i => (S i).length)) :
    Makes Γ (fun i => counts (T i) (N i) (S i)) (fun i => (S i).length) := by
  apply Makes.pair
  · exact v.filter (m:=fun i t => !matchAt (N i) t)
      (fun _ _ _ p _ t => (fast_match (p.get z) t).neg)
  apply (v.filter (m:=fun i => flagged (T i))
    (fun _ _ _ p _ t => fast_flagged (p.get q) t)).join
  intro J Δ π p t
  exact (t.length ((p.small s).le (fun _ => List.length_filter_le ..))).relax
    (fun _ => List.length_filter_le ..)

theorem make_stats (q : Quick Γ S) (t : Quick Γ T)
    (z : Quick Γ (fun i => here (S i) (T i) (k i)))
    (s : bounded Γ.size (fun i => (S i).length)) :
    Makes Γ (fun i => stats (S i) (T i) (k i)) (fun i => (S i).length) := by
  apply (make_assign z q).join
  intro J Δ π p y
  apply (y.batch (op:=fun i _ => counts (T (π i)) (here (S (π i)) (T (π i)) (k (π i)))) ?_).relax
    (by intro; simp [assign])
  intro K Ω ρ x e _ _ v
  have g := p.compose e
  exact make_counts (g.get t) (g.get z) v ((g.small s).le (fun _ => group_bound ..))

theorem make_ids (q : Quick Γ S) (z : Quick Γ (fun i => here (S i) (T i) (k i))) :
    Makes Γ (fun i => ids (S i) (T i) (k i)) (fun i => (S i).length) := by
  apply (make_assign z q).join
  intro J Δ π p y
  exact y.keys.relax (by intro; simp [assign])

theorem make_kit (q : Quick Γ S) (t : Quick Γ T) (v : Quick Γ a) (l : Quick Γ k)
    (s : bounded Γ.size (fun i => (S i).length))
    (z : Quick Γ (fun i => here (S i) (T i) (k i)))
    (m : Quick Γ (fun i => prev (S i) (T i) (k i)))
    (d : ∀ i, Ready (S i) (T i) (R i)) :
    Makes Γ (fun i => kit (S i) (T i) (a i) (k i)) (fun i => (S i).length) := by
  apply (z.cost _).pair
  apply (make_stage q z m l s (fun _ => (d _).sound _)).pair
  apply ((make_stats q t z s).pair (make_ids q z)).join
  intro J Δ π p y
  apply (y.first.cost _).pair
  apply (y.second.cost _).pair
  apply (y.second.filter (m:=fun j i => decide (a (π j)+1 ≤ mass (S (π j)) (T (π j)) (k (π j)) i))
    ?_).relax (fun _ => present_count ..)
  intro K Ω ρ x w h u
  exact ((p.compose w).get v).succ.le (((w.get y.first).get u).unwrap
    (fun j => stats_read (h j))).second

theorem make_deck (q : Quick Γ S) (t : Quick Γ T) (v : Quick Γ a) (l : Quick Γ h)
    (s : bounded Γ.size (fun i => (S i).length)) (u : TinyCost Γ h)
    (d : ∀ i, Ready (S i) (T i) (R i)) :
    Makes Γ (fun i => deck (S i) (T i) (a i) (h i)) (fun i => (S i).length) := by
  have b := (u.sum (tinyConst _ 1)).range l.succ
  apply b.keyed
  intro J Δ π x p m y
  have z : TinyCost Δ x :=
    TinyCost.ofLe (a:=fun j => h (π j)) (Soft.reindex p u)
      (fun j => Nat.le_of_lt_succ (List.mem_range.mp (m j)))
  have v0 := p.get q
  have v1 := p.get t
  have v2 := p.small s
  apply ((make_layer v0 v1 v2 y z).pair (make_layer v0 v1 v2
    (y.sub (constant Δ 1)) (z.ofLe (fun _ => Nat.sub_le ..)))).join
  intro K Ω ρ w c
  exact make_kit (w.get v0) (w.get v1) ((p.compose w).get v) (w.get y)
    (w.small v2) c.first c.second (fun _ => d _)

end
end Reach.Rails

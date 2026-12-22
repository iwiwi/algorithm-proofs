module
public import Reach.SocketLinks

@[expose] public section

/-! Complete cost for a recompression from explicit edges, stored meshes, and a readable change of gauges. -/
namespace Reach.Sockets
open Alg Contours Signs Sweeps
variable {n i j k x y z : Nat} {a b d : Bool} {L M : List Mesh} {W U : Mesh}
  {l r : List Arc} {p q s t : Sheet Nat} {T : PredV Nat} {E H : Net Nat}
  {f g : Nat → Bool} {c : Frame Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {L : I → List Mesh} {W : I → Mesh} {A : I → Hub.Wiring}
  {i j x y : I → Nat} {b : I → Bool} {f : I → Nat → Bool}
  {c : I → Contours.Frame Nat} {E : I → Net Nat} {T : I → PredV Nat}

def work (l : List Arc) (L : List Mesh) := l.length + tally Sweeps.length L

theorem size_assemble (l L) : (assemble l L).length ≤ work l L := by
  rw [assemble,List.length_append]
  exact Nat.add_le_add_left (zip_size (fun t => Nat.le_of_eq (arms_length t)) _) _

theorem size_feed (f l L) : (feed f l L).length ≤ work l L := by
  rw [feed,List.length_map]; exact size_assemble ..

theorem make_assemble (r : Quick Γ l) (u : Quick Γ L)
    (s : bounded Γ.size (fun i => (L i).length)) :
    Makes Γ (fun i => assemble (l i) (L i)) (fun i => work (l i) (L i)) := by
  apply Hub.combine (r.cost _)
  · apply ((u.zipIdx s).relax (b:=fun i => work (l i) (L i))
      (fun _ => Nat.le_trans (tally_length ..) (Nat.le_add_left ..))).join
    intro J Δ π p t
    exact (t.concatMap (op:=fun _ => arms) (w:=fun _ z => Sweeps.length z.1)
      (fun _ _ _ _ _ a => make_arms a)
      (fun _ _ _ => Nat.le_of_eq (arms_length _))).relax
      (by intro j; rw [tally_zip]; exact Nat.le_add_left ..)
  exact Soft.point (fun _ => Nat.le_succ_of_le (Nat.le_add_right ..))

theorem make_signed (r : Quick Γ l) (h : Access Γ f) :
    Makes Γ (fun i => (l i).map (sign (f i))) (fun i => (l i).length) :=
  r.map (m:=fun i => sign (f i)) (fun _ _ _ p _ a =>
    a.first.pair (a.second.first.pair
      (xor_fast (xor_fast a.second.second (h _ _ _ p a.first)) (h _ _ _ p a.second.first))))

theorem make_feed (r : Quick Γ l) (u : Quick Γ L)
    (s : bounded Γ.size (fun i => (L i).length)) (g : Access Γ f) :
    Makes Γ (fun i => feed (f i) (l i) (L i)) (fun i => work (l i) (L i)) := by
  apply (make_assemble r u s).join
  intro J Δ π p t
  exact (make_signed t (f:=fun j => f (π j)) (g.get p)).relax (fun _ => size_assemble ..)

theorem make_repair (r : Quick Γ l) (u : Quick Γ L)
    (s : bounded Γ.size (fun i => (L i).length)) (g : Access Γ f)
    (a : Nav Γ c) (d : ∀ i, Drawn (c i) (T i) (E i))
    (z : ∀ i, Cert (E i) (graph (feed (f i) (l i) (L i))) (T i)) :
    Compact Γ (fun i => repair (c i) (f i) (l i) (L i))
      (fun i => work (l i) (L i) + total (c i)) (fun i => total (c i)) := by
  apply Compact.stage ((make_feed r u s g).relax
    (b:=fun i => work (l i) (L i) + total (c i)) (fun _ => Nat.le_add_right ..))
  intro J Δ π p m
  have k := make_mesh m (a.get p) (T:=fun j => T (π j)) (E:=fun j => E (π j))
    (fun _ => d _) (fun _ => z _)
  exact ⟨k.work.relax (fun _ => Nat.add_le_add_right (size_feed ..) _),k.count⟩

end Reach.Sockets

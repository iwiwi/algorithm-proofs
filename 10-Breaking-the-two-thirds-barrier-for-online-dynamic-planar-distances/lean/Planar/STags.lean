module
public import Planar.SInput

@[expose] public section

namespace Planar.SCPU
open Target QAugment QSplit QCap Cell
namespace Dict
variable {A : Type} {r : Nat}

def side : Fin r ⊕ Fin r → Dart r
  | .inl e => (e,false)
  | .inr e => (e,true)
def unSide : Dart r → Fin r ⊕ Fin r
  | (e,false) => .inl e
  | (e,true) => .inr e

def port (r : Nat) : Dict (Dart r) :=
  ((fin r).sum (fin r)).transfer side unSide
    (by rintro ⟨e,_|_⟩ <;> rfl) (by rintro (_|_) <;> rfl)

theorem port_code (x : Dart r) : (port r).key x = code x := by
  rcases x with ⟨x,_|_⟩ <;> rfl

def pos : A ⊕ (A ⊕ A) → Part A
  | .inl e => .start e
  | .inr (.inl e) => .mid e
  | .inr (.inr e) => .stop e
def unPos : Part A → A ⊕ (A ⊕ A)
  | .start e => .inl e
  | .mid e => .inr (.inl e)
  | .stop e => .inr (.inr e)
def part (d : Dict A) : Dict (Part A) :=
  (d.sum (d.sum d)).transfer pos unPos (by intro x;cases x <;> rfl)
    (by rintro (_|_|_) <;> rfl)

def rayForm : Part (Part A) → Ray A
  | .start (.start d) => .edge d
  | .start (.mid d) => .cross d
  | .start (.stop d) => .out d
  | .mid (.start d) => .leg d
  | .mid (.mid d) => .band d
  | .mid (.stop d) => .inner d
  | .stop (.start d) => .front d
  | .stop (.mid d) => .incline d
  | .stop (.stop d) => .spoke d

def unRay : Ray A → Part (Part A)
  | .edge d => .start (.start d)
  | .cross d => .start (.mid d)
  | .out d => .start (.stop d)
  | .leg d => .mid (.start d)
  | .band d => .mid (.mid d)
  | .inner d => .mid (.stop d)
  | .front d => .stop (.start d)
  | .incline d => .stop (.mid d)
  | .spoke d => .stop (.stop d)

def ray (d : Dict A) : Dict (Ray A) :=
  d.part.part.transfer rayForm unRay (by intro x;cases x <;> rfl)
    (by intro x;cases x <;> rename_i y <;> cases y <;> rfl)

theorem part_limit (d : Dict A) {M} (h : ∀ x, d.key x < M) (x) : d.part.key x < 4*M := by
  cases x <;> rename_i x <;> have := h x <;>
    simp only [part,transfer,unPos,sum,alt] <;> omega

theorem ray_limit (d : Dict A) {M} (h : ∀ x, d.key x < M) (x) : d.ray.key x < 4*(4*M) :=
  d.part.part_limit (d.part_limit h) (unRay x)

end Dict

def aug (r : Nat) := (Dict.port r).part.ray

theorem aug_limit {r} (e : Incidence r) : (aug r).key e < 4*(4*(4*(2*r+1))) :=
  (Dict.port r).part.ray_limit ((Dict.port r).part_limit (by
    rintro ⟨x,b⟩;rw [Dict.port_code]; cases b <;> simp [code] <;> omega)) e

namespace Ctx
variable {I : Type} {G : Ctx I} {A : I → Type} {d : ∀ i, Dict (A i)} {r : I → Nat}

theorem Enum.port (x : G.Enum (fun i => Dict.fin (r i))) :
    G.Enum (fun i => Dict.port (r i)) := by
  unfold Dict.port
  apply Enum.transfer
  exact x.sum x

theorem Enum.part (x : G.Enum d) : G.Enum (fun i => (d i).part) := by
  unfold Dict.part;apply Enum.transfer;exact x.sum (x.sum x)
theorem Enum.ray (x : G.Enum d) : G.Enum (fun i => (d i).ray) := by
  unfold Dict.ray;apply Enum.transfer;exact x.part.part

theorem ReadAt.port (v : ∀ i, Dart (r i) → Cell)
    (l : G.ReadAt (fun i => Dict.fin (r i)) (fun i x => v i (x,false)))
    (h : G.ReadAt (fun i => Dict.fin (r i)) (fun i x => v i (x,true))) :
    G.ReadAt (fun i => Dict.port (r i)) v := by
  unfold Dict.port;apply ReadAt.transfer;exact ReadAt.sum _ l h

theorem ReadAt.part (v : ∀ i, Part (A i) → Cell)
    (l : G.ReadAt d (fun i x => v i (.start x)))
    (m : G.ReadAt d (fun i x => v i (.mid x)))
    (h : G.ReadAt d (fun i x => v i (.stop x))) :
    G.ReadAt (fun i => (d i).part) v := by
  unfold Dict.part;apply ReadAt.transfer;apply ReadAt.sum
  · exact l
  · apply ReadAt.sum
    · exact m
    · exact h

theorem ReadAt.ray (v : ∀ i, Ray (A i) → Cell)
    (p : G.ReadAt d (fun i x => v i (.edge x)))
    (q : G.ReadAt d (fun i x => v i (.cross x)))
    (r : G.ReadAt d (fun i x => v i (.out x)))
    (s : G.ReadAt d (fun i x => v i (.leg x)))
    (t : G.ReadAt d (fun i x => v i (.band x)))
    (u : G.ReadAt d (fun i x => v i (.inner x)))
    (w : G.ReadAt d (fun i x => v i (.front x)))
    (y : G.ReadAt d (fun i x => v i (.incline x)))
    (z : G.ReadAt d (fun i x => v i (.spoke x))) :
    G.ReadAt (fun i => (d i).ray) v := by
  unfold Dict.ray;apply ReadAt.transfer;apply ReadAt.part
  · apply ReadAt.part
    · exact p
    · exact q
    · exact r
  · apply ReadAt.part
    · exact s
    · exact t
    · exact u
  · apply ReadAt.part
    · exact w
    · exact y
    · exact z

theorem Enum.follow (a : G.Enum d) (g : ∀ i, A i → A i)
    (v : G.ReadAt d (fun i x => nat ((d i).key (g i x)))) :
    G.Follow d g :=
  fun ⦃_ _ _ _⦄ h m => ⟨v h m,(a.codes.pull h).count _⟩

end Ctx
end Planar.SCPU

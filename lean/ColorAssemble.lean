import ColorAlignment

namespace TreeColors
noncomputable section
namespace MatchBox
open Sign Rewrite

theorem shift (w : Text) (g : Strip) :
    tick :: (right w ++ g) = left w ++ tick :: g := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    exact congrArg (fun l => tick::ink a::l) ih

theorem addTile {u v w y xs} (e : Bal u (v++y) xs) :
    Bal (w++u) v (tile w y::xs) := by
  change tick :: (right (w++u) ++ bar :: tick :: (right v ++ (right y ++ top xs))) =
    left w ++ bot xs
  rw [show right (w++u) = right w ++ right u from List.flatMap_append,
    List.append_assoc,shift]
  exact congrArg (List.append (left w)) (by
    simpa [Bal,right,List.flatMap_append,List.append_assoc] using e)

def Can (n : Nat) (G : Duet.Game) (u v : Text) :=
  ∃ xs, Legal (code n G) xs ∧ Bal u v xs

theorem addCopy {n G u v} {a : Duet.Word} (h : ∀ i ∈ a, i ≤ n)
    (p : Can n G u (v ++ tag a)) : Can n G (tag a ++ u) v := by
  induction a generalizing v with
  | nil => simpa [tag] using p
  | cons i a ih =>
    have l : i < n+1 := Nat.lt_succ_of_le (h _ List.mem_cons_self)
    have m : copy i ∈ code n G := List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i,List.mem_range.mpr l,rfl⟩))
    have eq : v++tag (i::a) = (v++[some i])++tag a := by simp [tag]
    rw [eq] at p
    obtain ⟨xs,b,e⟩ := ih (fun _ s => h _ (List.mem_cons_of_mem _ s)) p
    exact ⟨copy i::xs,List.forall_mem_cons.mpr ⟨m,b⟩,addTile (w:=[some i]) e⟩

def allowed (n : Nat) (s : Duet.Board) :=
  (∀ a ∈ s.1, a ≤ n) ∧ ∀ a ∈ s.2, a ≤ n

theorem move {n G s t} (b : Duet.Small n G) (h : allowed n s)
    (p : Duet.Move G.2 s t) :
    allowed n t ∧ (Can n G (state t) [] → Can n G (state s) []) := by
  obtain ⟨d,m,⟨a,r,e⟩,⟨z,f,g⟩⟩ := p
  have la : ∀ i ∈ a, i ≤ n := fun i l => h.1 _ (r.symm ▸ List.mem_append_right _ l)
  have lz : ∀ i ∈ z, i ≤ n := fun i l => h.2 _ (f.symm ▸ List.mem_append_right _ l)
  obtain ⟨_,c,_,k⟩ := b.2.2.2 _ m
  constructor
  · unfold allowed
    rw [e,g]
    exact ⟨fun i t => (List.mem_append.mp t).elim (c.2 i) (la i),
      fun i t => (List.mem_append.mp t).elim (k.2 i) (lz i)⟩
  have ts : t = (d.1.2++a,d.2.2++z) := Prod.ext e g
  have ss : s = (d.1.1++a,d.2.1++z) := Prod.ext r f
  rw [ts,ss,pad,pad]
  rintro ⟨xs,l,q⟩
  have v : Can n G [] (tag a.reverse ++ write d ++ tag z) :=
    ⟨border::xs,List.forall_mem_cons.mpr ⟨by simp [code],l⟩,
      by simpa [Bal,top,bot,right,border,write,List.append_assoc] using q⟩
  obtain ⟨ys,w,j⟩ := addCopy lz v
  rw [List.append_nil] at j
  have tileMem : turn d ∈ code n G :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  rw [List.append_assoc]
  apply addCopy (a:=a.reverse) (fun _ t => la _ (List.mem_reverse.mp t))
  exact ⟨turn d::ys,List.forall_mem_cons.mpr ⟨tileMem,w⟩,addTile (w:=read d) j⟩

theorem assemble {n G k s} (b : Duet.Small n G) (h : allowed n s)
    (p : Path (Duet.Move G.2) k s ([],[])) : Can n G (state s) [] := by
  generalize e : (([],[]) : Duet.Board) = t at p
  induction p with
  | stay =>
    rw [← e]
    exact ⟨[ending],fun _ t => by simp [code,List.mem_singleton.mp t],rfl⟩
  | via m _ ih =>
    obtain ⟨a,v⟩ := move b h m
    exact v (ih a e)

theorem complete {n G k} (b : Duet.Small n G) (p : Duet.Clears G k) :
    ∃ m, Match (code n G) m := by
  obtain ⟨xs,q,e⟩ := assemble b ⟨b.1.2,b.2.1.2⟩ p
  refine ⟨_,startAt G.1 :: xs,List.forall_mem_cons.mpr ⟨by simp [code],q⟩,rfl,
    List.cons_ne_nil _ _,?_⟩
  change start :: tick :: ((right (state G.1) ++ [bar,tick]) ++ top xs) =
    start :: bot xs
  simpa [Bal,right,List.append_assoc] using congrArg (List.cons start) e

theorem reduction {n} : Duet.longest n < size n := by
  obtain ⟨G,b,p,h⟩ := (Duet.attained n).1
  obtain ⟨q,t⟩ := minimumSpec (complete b p)
  have l := (attained n).2 _ ⟨code n G,budget b,q,t⟩
  obtain ⟨i,a,c⟩ := sound q
  exact Nat.lt_of_le_of_lt (h i c) (Nat.lt_of_lt_of_le a l)

end MatchBox

theorem twentySecondLarge : 256 ≤ twentySecondEntry :=
  Nat.le_trans twentyFirstLarge (Nat.le_of_lt twentySecondWins)

namespace PlotScale
theorem twentyThirdJump : unit twentySecondEntry < twentyThirdEntry :=
  Nat.lt_trans (Duet.Engine.lower (Nat.le_trans (by decide : 4 ≤ 256) twentySecondLarge))
    MatchBox.reduction
end PlotScale

theorem twentyThirdWins : twentySecondEntry < twentyThirdEntry :=
  Nat.lt_trans (PlotScale.rise (Nat.le_trans (by decide) twentySecondLarge)) PlotScale.twentyThirdJump


end
end TreeColors

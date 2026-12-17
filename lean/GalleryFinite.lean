import GalleryChoices

namespace Galleries
open Classical
noncomputable section

universe u
variable {X : Type u} {A : Art X} {p : Plot X}

def reflects (l : List (Plot X)) := l ++ l.map turn

theorem reverse {l : List (Plot X)} {a b c d}
    (e : agrees (reflects l) a b c d) : agrees (reflects l) b a d c := by
  intro f t
  rcases List.mem_append.mp t with s|s
  · exact e (turn f) <| List.mem_append_right _ (List.mem_map.mpr ⟨_,s,rfl⟩)
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp s
  exact e g (List.mem_append_left _ h)

theorem mask.smallOf (u : small A) : small (mask A) := by
  obtain ⟨l,h⟩ := u
  refine ⟨choices (reflects l),?_⟩
  intro f a
  apply chooseTree
  induction a with
  | full => exact fun _ _ _ _ _ => Iff.rfl
  | base b => exact fun _ _ _ _ e => e _ <| List.mem_append_left _ (h _ b)
  | flip _ i => exact fun _ _ _ _ e => i _ _ _ _ (reverse e)
  | stack _ _ i j => exact fun _ _ _ _ e => and_congr (i _ _ _ _ e) (j _ _ _ _ e)
  | invert _ i => exact fun _ _ _ _ e => not_congr (i _ _ _ _ e)

theorem linkBound (u : small A) : small (links A) := by
  obtain ⟨l,h⟩ := u
  refine ⟨l ++ l.flatMap (fun p => l.map (join p)),?_⟩
  rintro r (a|⟨p,q,v,b,rfl⟩)
  · exact List.mem_append_left _ (h _ a)
  exact List.mem_append_right _ <| List.mem_flatMap.mpr
    ⟨p,h _ v,List.mem_map.mpr ⟨_,h _ b,rfl⟩⟩

theorem finite (l : List (Plot X)) (k : Nat) : small (art l k) := by
  induction k with
  | zero => exact mask.smallOf ⟨l,fun _ u => u⟩
  | succ _ h => exact mask.smallOf (linkBound h)

end
end Galleries

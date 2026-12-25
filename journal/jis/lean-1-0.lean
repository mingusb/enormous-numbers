def color : (d k : Nat) → Scene → Palette d k
  | 0,k,s => board k s
  | d+1,k,s => (board k s, fun c => ∃ x, color d (k+1) (add x s) = c)
def shade (d n : Nat) : Palette d 1 := color d 1 (fun _ => stair n)
def fresh (d n : Nat) := ∀ i < n, shade d i ≠ shade d n

def Enough (n b : Nat) := ∀ f, Allowed n f → Works f b
def bits (n : Nat) := minimum (Enough n)
def twentyFirstEntry := Wire.bits twentiethEntry

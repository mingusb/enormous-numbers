def Counter (n r N : Nat) := ∃ C, ¬Found n r N C
def run (n r : Nat) := peak (Counter n r)
def twentySeventhEntry := KeySet.run twentySixthEntry twentySixthEntry

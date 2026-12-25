def run (d n : Nat) := record (@Fits d) (fun t => Box (n+t))
def fourthEntry := Vectors.run thirdEntry thirdEntry

def run (d n : Nat) := record (@Contains d) (fun i => Small (n+i))
def twentySecondEntry := Stair.run twentyFirstEntry twentyFirstEntry

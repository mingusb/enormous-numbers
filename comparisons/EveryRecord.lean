import BeaverTransfer

/-!
For the ledger in tag record-107, check both concrete numbers in each row.
All inequalities are on natural numbers. The proof does not evaluate BB,
BBB or any record to its digits.
-/

namespace BlogChecks
open BoardTransfer.Frame BlogExample TreeColors TreeColors.Certificate
noncomputable section

def Passed (x : Nat) : Prop :=
  BBB 1000 < x ∧ nestedBB 100 < x ∧ 2^(BBB 1000) ≤ x ∧ 2^(nestedBB 100) ≤ x

theorem firstScore (n : Nat) (e : n+27+2 ≤ 2^512) : 2^(BBB n) ≤ entry :=
  bbb_stable.score _ _ e

theorem nestedScore (n : Nat) (e : n+51+2 ≤ 2^512) : 2^(nestedBB n) ≤ entry :=
  Stable.score (r:=51) (f:=fun x => repeatOp BB (BB x) x)
    (bb_stable.repeat bb_stable) _ _ e

set_option exponentiation.threshold 512 in
theorem record001 : Passed entry :=
  ⟨beeping1000,ordinary100,firstScore _ (by decide +kernel),nestedScore _ (by decide +kernel)⟩

theorem Passed.higher {x y} (a : Passed x) (p : x < y) : Passed y :=
  ⟨Nat.lt_trans a.1 p, Nat.lt_trans a.2.1 p,
    Nat.le_trans a.2.2.1 (Nat.le_of_lt p), Nat.le_trans a.2.2.2 (Nat.le_of_lt p)⟩

theorem record002 : Passed secondEntry := record001.higher link002
theorem record003 : Passed thirdEntry := record002.higher link003
theorem record004 : Passed fourthEntry := record003.higher link004
theorem record005 : Passed fifthEntry := record004.higher link005
theorem record006 : Passed sixthEntry := record005.higher link006
theorem record007 : Passed seventhEntry := record006.higher link007
theorem record008 : Passed eighthEntry := record007.higher link008
theorem record009 : Passed ninthEntry := record008.higher link009
theorem record010 : Passed tenthEntry := record009.higher link010
theorem record011 : Passed eleventhEntry := record010.higher link011
theorem record012 : Passed twelfthEntry := record011.higher link012
theorem record013 : Passed thirteenthEntry := record012.higher link013
theorem record014 : Passed fourteenthEntry := record013.higher link014
theorem record015 : Passed fifteenthEntry := record014.higher link015
theorem record016 : Passed sixteenthEntry := record015.higher link016
theorem record017 : Passed seventeenthEntry := record016.higher link017
theorem record018 : Passed eighteenthEntry := record017.higher link018
theorem record019 : Passed nineteenthEntry := record018.higher link019
theorem record020 : Passed twentiethEntry := record019.higher link020
theorem record021 : Passed twentyFirstEntry := record020.higher link021
theorem record022 : Passed twentySecondEntry := record021.higher link022
theorem record023 : Passed twentyThirdEntry := record022.higher link023
theorem record024 : Passed twentyFourthEntry := record023.higher link024
theorem record025 : Passed twentyFifthEntry := record024.higher link025
theorem record026 : Passed twentySixthEntry := record025.higher link026
theorem record027 : Passed twentySeventhEntry := record026.higher link027
theorem record028 : Passed twentyEighthEntry := record027.higher link028
theorem record029 : Passed twentyNinthEntry := record028.higher link029
theorem record030 : Passed thirtiethEntry := record029.higher link030
theorem record031 : Passed thirtyFirstEntry := record030.higher link031
theorem record032 : Passed thirtySecondEntry := record031.higher link032
theorem record033 : Passed thirtyThirdEntry := record032.higher link033
theorem record034 : Passed thirtyFourthEntry := record033.higher link034
theorem record035 : Passed thirtyFifthEntry := record034.higher link035
theorem record036 : Passed thirtySixthEntry := record035.higher link036
theorem record037 : Passed thirtySeventhEntry := record036.higher link037
theorem record038 : Passed thirtyEighthEntry := record037.higher link038
theorem record039 : Passed thirtyNinthEntry := record038.higher link039
theorem record040 : Passed fortiethEntry := record039.higher link040
theorem record041 : Passed fortyFirstEntry := record040.higher link041
theorem record042 : Passed fortySecondEntry := record041.higher link042
theorem record043 : Passed fortyThirdEntry := record042.higher link043
theorem record044 : Passed fortyFourthEntry := record043.higher link044
theorem record045 : Passed fortyFifthEntry := record044.higher link045
theorem record046 : Passed fortySixthEntry := record045.higher link046
theorem record047 : Passed fortySeventhEntry := record046.higher link047
theorem record048 : Passed fortyEighthEntry := record047.higher link048
theorem record049 : Passed fortyNinthEntry := record048.higher link049
theorem record050 : Passed fiftiethEntry := record049.higher link050
theorem record051 : Passed fiftyFirstEntry := record050.higher link051
theorem record052 : Passed fiftySecondEntry := record051.higher link052
theorem record053 : Passed fiftyThirdEntry := record052.higher link053
theorem record054 : Passed fiftyFourthEntry := record053.higher link054
theorem record055 : Passed fiftyFifthEntry := record054.higher link055
theorem record056 : Passed fiftySixthEntry := record055.higher link056
theorem record057 : Passed fiftySeventhEntry := record056.higher link057
theorem record058 : Passed fiftyEighthEntry := record057.higher link058
theorem record059 : Passed fiftyNinthEntry := record058.higher link059
theorem record060 : Passed sixtiethEntry := record059.higher link060
theorem record061 : Passed sixtyFirstEntry := record060.higher link061
theorem record062 : Passed sixtySecondEntry := record061.higher link062
theorem record063 : Passed sixtyThirdEntry := record062.higher link063
theorem record064 : Passed sixtyFourthEntry := record063.higher link064
theorem record065 : Passed sixtyFifthEntry := record064.higher link065
theorem record066 : Passed sixtySixthEntry := record065.higher link066
theorem record067 : Passed sixtySeventhEntry := record066.higher link067
theorem record068 : Passed sixtyEighthEntry := record067.higher link068
theorem record069 : Passed sixtyNinthEntry := record068.higher link069
theorem record070 : Passed seventiethEntry := record069.higher link070
theorem record071 : Passed seventyFirstEntry := record070.higher link071
theorem record072 : Passed seventySecondEntry := record071.higher link072
theorem record073 : Passed seventyThirdEntry := record072.higher link073
theorem record074 : Passed seventyFourthEntry := record073.higher link074
theorem record075 : Passed seventyFifthEntry := record074.higher link075
theorem record076 : Passed seventySixthEntry := record075.higher link076
theorem record077 : Passed seventySeventhEntry := record076.higher link077
theorem record078 : Passed seventyEighthEntry := record077.higher link078
theorem record079 : Passed seventyNinthEntry := record078.higher link079
theorem record080 : Passed eightiethEntry := record079.higher link080
theorem record081 : Passed eightyFirstEntry := record080.higher link081
theorem record082 : Passed eightySecondEntry := record081.higher link082
theorem record083 : Passed eightyThirdEntry := record082.higher link083
theorem record084 : Passed eightyFourthEntry := record083.higher link084
theorem record085 : Passed eightyFifthEntry := record084.higher link085
theorem record086 : Passed eightySixthEntry := record085.higher link086
theorem record087 : Passed eightySeventhEntry := record086.higher link087
theorem record088 : Passed eightyEighthEntry := record087.higher link088
theorem record089 : Passed eightyNinthEntry := record088.higher link089
theorem record090 : Passed ninetiethEntry := record089.higher link090
theorem record091 : Passed ninetyFirstEntry := record090.higher link091
theorem record092 : Passed ninetySecondEntry := record091.higher link092
theorem record093 : Passed ninetyThirdEntry := record092.higher link093
theorem record094 : Passed ninetyFourthEntry := record093.higher link094
theorem record095 : Passed ninetyFifthEntry := record094.higher link095
theorem record096 : Passed ninetySixthEntry := record095.higher link096
theorem record097 : Passed ninetySeventhEntry := record096.higher link097
theorem record098 : Passed ninetyEighthEntry := record097.higher link098
theorem record099 : Passed ninetyNinthEntry := record098.higher link099
theorem record100 : Passed hundredthEntry := record099.higher link100
theorem record101 : Passed hundredFirstEntry := record100.higher link101
theorem record102 : Passed hundredSecondEntry := record101.higher link102
theorem record103 : Passed hundredThirdEntry := record102.higher link103
theorem record104 : Passed hundredFourthEntry := record103.higher link104
theorem record105 : Passed hundredFifthEntry := record104.higher link105
theorem record106 : Passed hundredSixthEntry := record105.higher link106
theorem record107 : Passed hundredSeventhEntry := record106.higher link107

def ledger : List Nat :=
  [entry,
   secondEntry,
   thirdEntry,
   fourthEntry,
   fifthEntry,
   sixthEntry,
   seventhEntry,
   eighthEntry,
   ninthEntry,
   tenthEntry,
   eleventhEntry,
   twelfthEntry,
   thirteenthEntry,
   fourteenthEntry,
   fifteenthEntry,
   sixteenthEntry,
   seventeenthEntry,
   eighteenthEntry,
   nineteenthEntry,
   twentiethEntry,
   twentyFirstEntry,
   twentySecondEntry,
   twentyThirdEntry,
   twentyFourthEntry,
   twentyFifthEntry,
   twentySixthEntry,
   twentySeventhEntry,
   twentyEighthEntry,
   twentyNinthEntry,
   thirtiethEntry,
   thirtyFirstEntry,
   thirtySecondEntry,
   thirtyThirdEntry,
   thirtyFourthEntry,
   thirtyFifthEntry,
   thirtySixthEntry,
   thirtySeventhEntry,
   thirtyEighthEntry,
   thirtyNinthEntry,
   fortiethEntry,
   fortyFirstEntry,
   fortySecondEntry,
   fortyThirdEntry,
   fortyFourthEntry,
   fortyFifthEntry,
   fortySixthEntry,
   fortySeventhEntry,
   fortyEighthEntry,
   fortyNinthEntry,
   fiftiethEntry,
   fiftyFirstEntry,
   fiftySecondEntry,
   fiftyThirdEntry,
   fiftyFourthEntry,
   fiftyFifthEntry,
   fiftySixthEntry,
   fiftySeventhEntry,
   fiftyEighthEntry,
   fiftyNinthEntry,
   sixtiethEntry,
   sixtyFirstEntry,
   sixtySecondEntry,
   sixtyThirdEntry,
   sixtyFourthEntry,
   sixtyFifthEntry,
   sixtySixthEntry,
   sixtySeventhEntry,
   sixtyEighthEntry,
   sixtyNinthEntry,
   seventiethEntry,
   seventyFirstEntry,
   seventySecondEntry,
   seventyThirdEntry,
   seventyFourthEntry,
   seventyFifthEntry,
   seventySixthEntry,
   seventySeventhEntry,
   seventyEighthEntry,
   seventyNinthEntry,
   eightiethEntry,
   eightyFirstEntry,
   eightySecondEntry,
   eightyThirdEntry,
   eightyFourthEntry,
   eightyFifthEntry,
   eightySixthEntry,
   eightySeventhEntry,
   eightyEighthEntry,
   eightyNinthEntry,
   ninetiethEntry,
   ninetyFirstEntry,
   ninetySecondEntry,
   ninetyThirdEntry,
   ninetyFourthEntry,
   ninetyFifthEntry,
   ninetySixthEntry,
   ninetySeventhEntry,
   ninetyEighthEntry,
   ninetyNinthEntry,
   hundredthEntry,
   hundredFirstEntry,
   hundredSecondEntry,
   hundredThirdEntry,
   hundredFourthEntry,
   hundredFifthEntry,
   hundredSixthEntry,
   hundredSeventhEntry]

theorem count : ledger.length = 107 := by rfl

def correct (l : List Nat) : Prop := ∀ x ∈ l, Passed x
theorem empty : correct [] := by simp [correct]
theorem extend {x l} (a : Passed x) (b : correct l) : correct (x::l) := by
  intro y h
  rcases List.mem_cons.mp h with h|h
  · exact h.symm ▸ a
  · exact b y h

set_option maxRecDepth 8192 in
theorem all107 : ∀ x ∈ ledger, Passed x :=
  extend record001 <|
  extend record002 <|
  extend record003 <|
  extend record004 <|
  extend record005 <|
  extend record006 <|
  extend record007 <|
  extend record008 <|
  extend record009 <|
  extend record010 <|
  extend record011 <|
  extend record012 <|
  extend record013 <|
  extend record014 <|
  extend record015 <|
  extend record016 <|
  extend record017 <|
  extend record018 <|
  extend record019 <|
  extend record020 <|
  extend record021 <|
  extend record022 <|
  extend record023 <|
  extend record024 <|
  extend record025 <|
  extend record026 <|
  extend record027 <|
  extend record028 <|
  extend record029 <|
  extend record030 <|
  extend record031 <|
  extend record032 <|
  extend record033 <|
  extend record034 <|
  extend record035 <|
  extend record036 <|
  extend record037 <|
  extend record038 <|
  extend record039 <|
  extend record040 <|
  extend record041 <|
  extend record042 <|
  extend record043 <|
  extend record044 <|
  extend record045 <|
  extend record046 <|
  extend record047 <|
  extend record048 <|
  extend record049 <|
  extend record050 <|
  extend record051 <|
  extend record052 <|
  extend record053 <|
  extend record054 <|
  extend record055 <|
  extend record056 <|
  extend record057 <|
  extend record058 <|
  extend record059 <|
  extend record060 <|
  extend record061 <|
  extend record062 <|
  extend record063 <|
  extend record064 <|
  extend record065 <|
  extend record066 <|
  extend record067 <|
  extend record068 <|
  extend record069 <|
  extend record070 <|
  extend record071 <|
  extend record072 <|
  extend record073 <|
  extend record074 <|
  extend record075 <|
  extend record076 <|
  extend record077 <|
  extend record078 <|
  extend record079 <|
  extend record080 <|
  extend record081 <|
  extend record082 <|
  extend record083 <|
  extend record084 <|
  extend record085 <|
  extend record086 <|
  extend record087 <|
  extend record088 <|
  extend record089 <|
  extend record090 <|
  extend record091 <|
  extend record092 <|
  extend record093 <|
  extend record094 <|
  extend record095 <|
  extend record096 <|
  extend record097 <|
  extend record098 <|
  extend record099 <|
  extend record100 <|
  extend record101 <|
  extend record102 <|
  extend record103 <|
  extend record104 <|
  extend record105 <|
  extend record106 <|
  extend record107 <| empty

#print axioms all107
#print axioms count

end
end BlogChecks

import ReturnMinimum

namespace ReturnLaw

set_option maxRecDepth 4096 in
/-- Four tosses on one walk, six on the other. -/
theorem examplePair :
    (pool [3,2]).length = 1024 ∧ hits (pool [3,2]) allHome = 120 ∧
    (sample [3,2]).length = 128 ∧ hits (sample [3,2]) allHome = 15 ∧
    ExactMinimum [3,2] 128 := by
  have e : hits (pool [3,2]) allHome = 120 := by
    rw [finalStep, finalStep]
    decide +kernel
  have w : ones 3 = 2 := by
    rw [show 3 = 2 * 1 + 1 from rfl, onesOdd, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have v : ones 2 = 1 := by
    rw [show 2 = 2*1 from rfl, onesEven, show 1 = 2*0+1 from rfl, onesOdd, onesZero]
  have z : 2^cost [3,2] = 128 := by
    change 2^(2*3-ones 3+(2*2-ones 2+0)) = 128
    rw [w,v]
  have d : 2^savings [3,2] = 8 := by
    change 2^(ones 3+(ones 2+0)) = 8
    rw [w,v]
  have u := scaled [3,2] allHome
  rw [e,d] at u
  have f := leastPrice [3,2]
  rw [optimum,z] at f
  exact ⟨by rw [fullSize]; rfl,e,(sampleSize _).trans z,by omega,f⟩

end ReturnLaw

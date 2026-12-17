import TreeColorsVictory
import ColorThirdScale
import ColorCompact
import ColorVectors
import ColorVectorScale
import ColorMinimal
import ColorHigman
import ColorWords
import ColorBlocks
import ColorGarden
import ColorRamsey
import ColorParty
import ColorPlot

open Completion.Protection.Direct.Compact.Certification
#check GameComparison.comparison
#check GameComparison.exponential
#check GameComparison.victory
#check TreeColors.secondWins
#check TreeColors.towerComparison
#check TreeColors.arrowComparison
#check TreeColors.thirdCount
#check TreeColors.thirdScale
#print axioms GameComparison.victory
#print axioms GameComparison.exponential

/- Direct checks of the named entries and the complete chain. -/
namespace TreeColors.Certificate
theorem link002 : entry < secondEntry := secondWins
theorem link003 : secondEntry < thirdEntry := thirdWins
theorem chain003 : entry < thirdEntry := Nat.lt_trans link002 link003
theorem link004 : thirdEntry < fourthEntry := fourthWins
theorem chain004 : entry < fourthEntry := Nat.lt_trans chain003 link004
theorem link005 : fourthEntry < fifthEntry := fifthWins
theorem chain005 : entry < fifthEntry := Nat.lt_trans chain004 link005
theorem link006 : fifthEntry < sixthEntry := sixthWins
theorem chain006 : entry < sixthEntry := Nat.lt_trans chain005 link006
theorem link007 : sixthEntry < seventhEntry := seventhWins
theorem chain007 : entry < seventhEntry := Nat.lt_trans chain006 link007
end TreeColors.Certificate
#print axioms TreeColors.secondWins
#print axioms TreeColors.dominatesLevels
#print axioms TreeColors.arrowComparison
#print axioms TreeColors.thirdWins
#print axioms TreeColors.thirdCount
#print axioms TreeColors.thirdScale
#print axioms TreeColors.towerComparison
#print axioms TreeColors.fourthEntry
#print axioms TreeColors.fourthWins
#print axioms TreeColors.compactPlay
#print axioms TreeColors.recordExact
#print axioms TreeColors.Vectors.dickson
#print axioms TreeColors.Vectors.exactRun
#print axioms TreeColors.Vectors.strategy
#print axioms TreeColors.fourthScale
#print axioms TreeColors.fifthEntry
#print axioms TreeColors.fifthWins
#print axioms TreeColors.shortestBad
#print axioms TreeColors.childrenGood
#print axioms TreeColors.Embeds.higman
#print axioms TreeColors.Words.exactRun
#print axioms TreeColors.Words.cascadeBound
#print axioms TreeColors.Words.extendsVector
#print axioms TreeColors.sixthEntry
#print axioms TreeColors.sixthWins
#print axioms TreeColors.pack
#print axioms TreeColors.Garden.kruskal
#print axioms TreeColors.Garden.exactRun
#print axioms TreeColors.Garden.tags
#print axioms TreeColors.Garden.packedBound
#print axioms TreeColors.Garden.aboveWords
#print axioms TreeColors.seventhEntry
#print axioms TreeColors.seventhWins
#print axioms TreeColors.Ramsey.infinite
#print axioms TreeColors.Ramsey.exactRun
#print axioms TreeColors.Ramsey.fromVector
#print axioms TreeColors.seventhScale
#print axioms TreeColors.PlotScale.secondJump
#print axioms TreeColors.PlotScale.thirdJump
#print axioms TreeColors.PlotScale.fourthJump
#print axioms TreeColors.PlotScale.fifthJump
#print axioms TreeColors.PlotScale.sixthJump
#print axioms TreeColors.PlotScale.seventhJump
#print axioms TreeColors.Certificate.chain007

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
import ColorMachine
import ColorMachineScale
import ColorQuery
import ColorStream
import ColorHydra
import ColorHydraScale
import ColorRewrite
import ColorRewriteScale
import ColorTable
import ColorFiniteModel
import ColorMaximal
import ColorUltra
import ColorEllis
import ColorSums
import ColorPackets
import ColorDuet
import ColorBracket
import ColorRadix
import ColorGoodstein
import ColorCarries
import ColorReserve
import ColorRadixScale
import ColorCalculus
import ColorNormalize
import ColorRealize
import ColorTime
import ColorCensus
import ColorReactor
import ColorReactionScale
import ColorLine
import ColorAlphabet
import ColorRich
import ColorFrame
import ColorWordSpace
import ColorLot
import ColorMass
import ColorSuite
import ColorRare
import ColorIdeals
import ColorHilbert
import ColorWire
import ColorIndex
import ColorStair
import ColorMaclagan
import ColorStairScale
import ColorMatch
import ColorMatchBudget
import ColorPivot
import ColorAlignment
import ColorAssemble
import ColorMortality
import ColorDigits
import ColorMatrix
import ColorProduct
import ColorMix
import ColorEstimate
import ColorBalance
import ColorSchedule
import ColorPattern
import ColorLayers
import ColorOrderScale
import ColorCanonical
import ColorCoordinates
import ColorNames
import ColorKeyScale
import ColorFront
import ColorFrontLimit
import ColorGrowth
import ColorRatio
import ColorFactors
import ColorFractionBound
import ColorPriority
import ColorTickets
import ColorFractionTime
import ColorCells
import ColorSignal
import ColorFrameStep
import ColorSweep
import ColorAck
import ColorMosaic
import ColorPeriod
import ColorOverlap
import ColorTiling
import ColorStone
import ColorIdealPoint
import ColorWordEllis
import ColorAbsorb
import ColorBranch
import ColorGrove
import ColorRigid
import ColorLoom
import ColorTag
import ColorFusion
import ColorCoarsen
import ColorBinary
import ColorVisit
import ColorSubspace
import ColorAxes
import ColorPipeline
import ColorMassTail
import ColorQuantile
import ColorThreshold
import ColorParity
import ColorOdd
import ColorAbelian
import ColorTorsion
import ColorRoots
import ColorTorsionPlay
import ColorDyadic
import ColorInterval
import ColorDenominator
import ColorRefine
import ColorSeries
import ColorBand
import ColorCancellation
import ColorTranscendence
import ColorModes
import ColorProject
import ColorCapture
import ColorWalsh
import ColorBank
import ColorDictionary
import ColorStacks
import ColorStackTower
import ColorDeal
import ColorFiniteDye
import ColorStackSize
import ColorRelabel
import ColorSymmetry
import ColorVariableWidth
import ColorRankPlay
import ColorIdentity
import ColorEquation
import ColorBook
import ColorDegree
import ColorIntervals
import ColorUnary
import ColorPointer
import ColorReceipts
import ColorCapacity
import ColorMassive
import ColorSand
import ColorOdometer
import ColorDial
import ColorPisano
import ColorReturn
import ColorBoard
import ColorPartite
import ColorDisplay
import ColorCrossing
import ColorCapital
import ColorGambler
import ColorBrackets
import ColorPolynomial
import ColorDescent
import ColorFocus
import ColorReserves
import ColorConstellation
import ColorSensors
import ColorPlotkin
import ColorRigidity
import ColorPlans
import ColorBranches
import ColorReset
import ColorDifferences
import ColorResetClock
import ColorChorus
import ColorBaton
import ColorRevision
import ColorWaiting
import ColorRevisionsBound
import ColorRegister
import ColorLedger
import ColorRegisterSize
import ColorBoundary
import ColorSubdivision
import ColorOrientation
import ColorSphere
import ColorChannels
import ColorPalette
import ColorBid
import ColorStake
import ColorIncidence
import ColorShuffle
import ColorOpen
import ColorBeacons
import ColorOpenPrice
import ColorDice
import ColorDiceWeights
import ColorLamps
import ColorGrowthWord
import ColorPrefixOrder
import ColorRotor
import ColorEdgeBound
import ColorSubcube
import ColorSignals
import ColorDeadlines
import ColorFlip
import ColorPairSizes
import ColorPosition
import ColorErdos
import ColorWindows
import ColorUnitSum
import ColorSylvester
import ColorWave
import ColorPeriodic
import ColorSpectrum
import ColorFlatten
import ColorQuotes
import ColorEdgeTour
import ColorQueue
import ColorArcDual
import ColorRulers
import ColorBorel
import ColorChart
import ColorEcho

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
theorem link008 : seventhEntry < eighthEntry := eighthWins
theorem chain008 : entry < eighthEntry := Nat.lt_trans chain007 link008
theorem link009 : eighthEntry < ninthEntry := ninthWins
theorem chain009 : entry < ninthEntry := Nat.lt_trans chain008 link009
theorem link010 : ninthEntry < tenthEntry := tenthWins
theorem chain010 : entry < tenthEntry := Nat.lt_trans chain009 link010
theorem link011 : tenthEntry < eleventhEntry := eleventhWins
theorem chain011 : entry < eleventhEntry := Nat.lt_trans chain010 link011
theorem link012 : eleventhEntry < twelfthEntry := twelfthWins
theorem chain012 : entry < twelfthEntry := Nat.lt_trans chain011 link012
theorem link013 : twelfthEntry < thirteenthEntry := thirteenthWins
theorem chain013 : entry < thirteenthEntry := Nat.lt_trans chain012 link013
theorem link014 : thirteenthEntry < fourteenthEntry := fourteenthWins
theorem chain014 : entry < fourteenthEntry := Nat.lt_trans chain013 link014
theorem link015 : fourteenthEntry < fifteenthEntry := fifteenthWins
theorem chain015 : entry < fifteenthEntry := Nat.lt_trans chain014 link015
theorem link016 : fifteenthEntry < sixteenthEntry := sixteenthWins
theorem chain016 : entry < sixteenthEntry := Nat.lt_trans chain015 link016
theorem link017 : sixteenthEntry < seventeenthEntry := seventeenthWins
theorem chain017 : entry < seventeenthEntry := Nat.lt_trans chain016 link017
theorem link018 : seventeenthEntry < eighteenthEntry := eighteenthWins
theorem chain018 : entry < eighteenthEntry := Nat.lt_trans chain017 link018
theorem link019 : eighteenthEntry < nineteenthEntry := nineteenthWins
theorem chain019 : entry < nineteenthEntry := Nat.lt_trans chain018 link019
theorem link020 : nineteenthEntry < twentiethEntry := twentiethWins
theorem chain020 : entry < twentiethEntry := Nat.lt_trans chain019 link020
theorem link021 : twentiethEntry < twentyFirstEntry := twentyFirstWins
theorem chain021 : entry < twentyFirstEntry := Nat.lt_trans chain020 link021
theorem link022 : twentyFirstEntry < twentySecondEntry := twentySecondWins
theorem chain022 : entry < twentySecondEntry := Nat.lt_trans chain021 link022
theorem link023 : twentySecondEntry < twentyThirdEntry := twentyThirdWins
theorem chain023 : entry < twentyThirdEntry := Nat.lt_trans chain022 link023
theorem link024 : twentyThirdEntry < twentyFourthEntry := twentyFourthWins
theorem chain024 : entry < twentyFourthEntry := Nat.lt_trans chain023 link024
theorem link025 : twentyFourthEntry < twentyFifthEntry := twentyFifthWins
theorem chain025 : entry < twentyFifthEntry := Nat.lt_trans chain024 link025
theorem link026 : twentyFifthEntry < twentySixthEntry := twentySixthWins
theorem chain026 : entry < twentySixthEntry := Nat.lt_trans chain025 link026
theorem link027 : twentySixthEntry < twentySeventhEntry := twentySeventhWins
theorem chain027 : entry < twentySeventhEntry := Nat.lt_trans chain026 link027
theorem link028 : twentySeventhEntry < twentyEighthEntry := twentyEighthWins
theorem chain028 : entry < twentyEighthEntry := Nat.lt_trans chain027 link028
theorem link029 : twentyEighthEntry < twentyNinthEntry := twentyNinthWins
theorem chain029 : entry < twentyNinthEntry := Nat.lt_trans chain028 link029
theorem link030 : twentyNinthEntry < thirtiethEntry := thirtiethWins
theorem chain030 : entry < thirtiethEntry := Nat.lt_trans chain029 link030
theorem link031 : thirtiethEntry < thirtyFirstEntry := thirtyFirstWins
theorem chain031 : entry < thirtyFirstEntry := Nat.lt_trans chain030 link031
theorem link032 : thirtyFirstEntry < thirtySecondEntry := thirtySecondWins
theorem chain032 : entry < thirtySecondEntry := Nat.lt_trans chain031 link032
theorem link033 : thirtySecondEntry < thirtyThirdEntry := thirtyThirdWins
theorem chain033 : entry < thirtyThirdEntry := Nat.lt_trans chain032 link033
theorem link034 : thirtyThirdEntry < thirtyFourthEntry := thirtyFourthWins
theorem chain034 : entry < thirtyFourthEntry := Nat.lt_trans chain033 link034
theorem link035 : thirtyFourthEntry < thirtyFifthEntry := thirtyFifthWins
theorem chain035 : entry < thirtyFifthEntry := Nat.lt_trans chain034 link035
theorem link036 : thirtyFifthEntry < thirtySixthEntry := thirtySixthWins
theorem chain036 : entry < thirtySixthEntry := Nat.lt_trans chain035 link036
theorem link037 : thirtySixthEntry < thirtySeventhEntry := thirtySeventhWins
theorem chain037 : entry < thirtySeventhEntry := Nat.lt_trans chain036 link037
theorem link038 : thirtySeventhEntry < thirtyEighthEntry := thirtyEighthWins
theorem chain038 : entry < thirtyEighthEntry := Nat.lt_trans chain037 link038
theorem link039 : thirtyEighthEntry < thirtyNinthEntry := thirtyNinthWins
theorem chain039 : entry < thirtyNinthEntry := Nat.lt_trans chain038 link039
theorem link040 : thirtyNinthEntry < fortiethEntry := fortiethWins
theorem chain040 : entry < fortiethEntry := Nat.lt_trans chain039 link040
theorem link041 : fortiethEntry < fortyFirstEntry := fortyFirstWins
theorem chain041 : entry < fortyFirstEntry := Nat.lt_trans chain040 link041
theorem link042 : fortyFirstEntry < fortySecondEntry := fortySecondWins
theorem chain042 : entry < fortySecondEntry := Nat.lt_trans chain041 link042
theorem link043 : fortySecondEntry < fortyThirdEntry := fortyThirdWins
theorem chain043 : entry < fortyThirdEntry := Nat.lt_trans chain042 link043
theorem link044 : fortyThirdEntry < fortyFourthEntry := fortyFourthWins
theorem chain044 : entry < fortyFourthEntry := Nat.lt_trans chain043 link044
theorem link045 : fortyFourthEntry < fortyFifthEntry := fortyFifthWins
theorem chain045 : entry < fortyFifthEntry := Nat.lt_trans chain044 link045
theorem link046 : fortyFifthEntry < fortySixthEntry := fortySixthWins
theorem chain046 : entry < fortySixthEntry := Nat.lt_trans chain045 link046
theorem link047 : fortySixthEntry < fortySeventhEntry := fortySeventhWins
theorem chain047 : entry < fortySeventhEntry := Nat.lt_trans chain046 link047
theorem link048 : fortySeventhEntry < fortyEighthEntry := fortyEighthWins
theorem chain048 : entry < fortyEighthEntry := Nat.lt_trans chain047 link048
theorem link049 : fortyEighthEntry < fortyNinthEntry := fortyNinthWins
theorem chain049 : entry < fortyNinthEntry := Nat.lt_trans chain048 link049
theorem link050 : fortyNinthEntry < fiftiethEntry := fiftiethWins
theorem chain050 : entry < fiftiethEntry := Nat.lt_trans chain049 link050
theorem link051 : fiftiethEntry < fiftyFirstEntry := fiftyFirstWins
theorem chain051 : entry < fiftyFirstEntry := Nat.lt_trans chain050 link051
theorem link052 : fiftyFirstEntry < fiftySecondEntry := fiftySecondWins
theorem chain052 : entry < fiftySecondEntry := Nat.lt_trans chain051 link052
theorem link053 : fiftySecondEntry < fiftyThirdEntry := fiftyThirdWins
theorem chain053 : entry < fiftyThirdEntry := Nat.lt_trans chain052 link053
theorem link054 : fiftyThirdEntry < fiftyFourthEntry := fiftyFourthWins
theorem chain054 : entry < fiftyFourthEntry := Nat.lt_trans chain053 link054
theorem link055 : fiftyFourthEntry < fiftyFifthEntry := fiftyFifthWins
theorem chain055 : entry < fiftyFifthEntry := Nat.lt_trans chain054 link055
theorem link056 : fiftyFifthEntry < fiftySixthEntry := fiftySixthWins
theorem chain056 : entry < fiftySixthEntry := Nat.lt_trans chain055 link056
theorem link057 : fiftySixthEntry < fiftySeventhEntry := fiftySeventhWins
theorem chain057 : entry < fiftySeventhEntry := Nat.lt_trans chain056 link057
theorem link058 : fiftySeventhEntry < fiftyEighthEntry := fiftyEighthWins
theorem chain058 : entry < fiftyEighthEntry := Nat.lt_trans chain057 link058
theorem link059 : fiftyEighthEntry < fiftyNinthEntry := fiftyNinthWins
theorem chain059 : entry < fiftyNinthEntry := Nat.lt_trans chain058 link059
theorem link060 : fiftyNinthEntry < sixtiethEntry := sixtiethWins
theorem chain060 : entry < sixtiethEntry := Nat.lt_trans chain059 link060
theorem link061 : sixtiethEntry < sixtyFirstEntry := sixtyFirstWins
theorem chain061 : entry < sixtyFirstEntry := Nat.lt_trans chain060 link061
theorem link062 : sixtyFirstEntry < sixtySecondEntry := sixtySecondWins
theorem chain062 : entry < sixtySecondEntry := Nat.lt_trans chain061 link062
theorem link063 : sixtySecondEntry < sixtyThirdEntry := sixtyThirdWins
theorem chain063 : entry < sixtyThirdEntry := Nat.lt_trans chain062 link063
theorem link064 : sixtyThirdEntry < sixtyFourthEntry := sixtyFourthWins
theorem chain064 : entry < sixtyFourthEntry := Nat.lt_trans chain063 link064
theorem link065 : sixtyFourthEntry < sixtyFifthEntry := sixtyFifthWins
theorem chain065 : entry < sixtyFifthEntry := Nat.lt_trans chain064 link065
theorem link066 : sixtyFifthEntry < sixtySixthEntry := sixtySixthWins
theorem chain066 : entry < sixtySixthEntry := Nat.lt_trans chain065 link066
theorem link067 : sixtySixthEntry < sixtySeventhEntry := sixtySeventhWins
theorem chain067 : entry < sixtySeventhEntry := Nat.lt_trans chain066 link067
theorem link068 : sixtySeventhEntry < sixtyEighthEntry := sixtyEighthWins
theorem chain068 : entry < sixtyEighthEntry := Nat.lt_trans chain067 link068
theorem link069 : sixtyEighthEntry < sixtyNinthEntry := sixtyNinthWins
theorem chain069 : entry < sixtyNinthEntry := Nat.lt_trans chain068 link069
theorem link070 : sixtyNinthEntry < seventiethEntry := seventiethWins
theorem chain070 : entry < seventiethEntry := Nat.lt_trans chain069 link070
theorem link071 : seventiethEntry < seventyFirstEntry := seventyFirstWins
theorem chain071 : entry < seventyFirstEntry := Nat.lt_trans chain070 link071
theorem link072 : seventyFirstEntry < seventySecondEntry := seventySecondWins
theorem chain072 : entry < seventySecondEntry := Nat.lt_trans chain071 link072
theorem link073 : seventySecondEntry < seventyThirdEntry := seventyThirdWins
theorem chain073 : entry < seventyThirdEntry := Nat.lt_trans chain072 link073
theorem link074 : seventyThirdEntry < seventyFourthEntry := seventyFourthWins
theorem chain074 : entry < seventyFourthEntry := Nat.lt_trans chain073 link074
theorem link075 : seventyFourthEntry < seventyFifthEntry := seventyFifthWins
theorem chain075 : entry < seventyFifthEntry := Nat.lt_trans chain074 link075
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
#print axioms TreeColors.eighthEntry
#print axioms TreeColors.eighthWins
#print axioms TreeColors.Machine.unique
#print axioms TreeColors.Machine.bestSpec
#print axioms TreeColors.Machine.escapes
#print axioms TreeColors.Machine.exactSize
#print axioms TreeColors.Machine.rankRun
#print axioms TreeColors.Machine.outerRun
#print axioms TreeColors.Machine.demonstration
#print axioms TreeColors.PlotScale.eighthJump
#print axioms TreeColors.ninthEntry
#print axioms TreeColors.ninthWins
#print axioms TreeColors.Query.sensitive
#print axioms TreeColors.Query.uniform
#print axioms TreeColors.Query.attainable
#print axioms TreeColors.Scan.exactBest
#print axioms TreeColors.Scan.finiteDepth
#print axioms TreeColors.Scan.window
#print axioms TreeColors.Scan.optimalOR
#print axioms TreeColors.Scan.lower
#print axioms TreeColors.PlotScale.ninthJump
#print axioms TreeColors.tenthEntry
#print axioms TreeColors.tenthWins
#print axioms TreeColors.Hydra.termination
#print axioms TreeColors.Hydra.exactStop
#print axioms TreeColors.Hydra.strategy
#print axioms TreeColors.Hydra.atSummit
#print axioms TreeColors.Hydra.longBattle
#print axioms TreeColors.PlotScale.tenthJump
#print axioms TreeColors.eleventhEntry
#print axioms TreeColors.eleventhWins
#print axioms TreeColors.Rewrite.noShortcut
#print axioms TreeColors.Rewrite.exactDistance
#print axioms TreeColors.Rewrite.forced
#print axioms TreeColors.Rewrite.execute
#print axioms TreeColors.Rewrite.long
#print axioms TreeColors.PlotScale.eleventhJump
#print axioms TreeColors.twelfthEntry
#print axioms TreeColors.twelfthWins
#print axioms TreeColors.Table.rigid
#print axioms TreeColors.Table.sound
#print axioms TreeColors.Table.cardinal
#print axioms TreeColors.Table.forcedSize
#print axioms TreeColors.Table.fixed
#print axioms TreeColors.Table.existsModel
#print axioms TreeColors.Table.bound
#print axioms TreeColors.PlotScale.twelfthJump
#print axioms TreeColors.thirteenthEntry
#print axioms TreeColors.thirteenthWins
#print axioms TreeColors.Maximal.maximal
#print axioms TreeColors.Blocks.extend
#print axioms TreeColors.Blocks.idempotent
#print axioms TreeColors.Blocks.serves
#print axioms TreeColors.Blocks.infinite
#print axioms TreeColors.Blocks.exactRun
#print axioms TreeColors.Blocks.fromRamsey
#print axioms TreeColors.PlotScale.thirteenthJump
#print axioms TreeColors.fourteenthEntry
#print axioms TreeColors.fourteenthWins
#print axioms TreeColors.Duet.attained
#print axioms TreeColors.Duet.Engine.size
#print axioms TreeColors.Duet.Engine.unique
#print axioms TreeColors.Duet.Engine.terminal
#print axioms TreeColors.Duet.Engine.play
#print axioms TreeColors.Duet.Engine.dominates
#print axioms TreeColors.Duet.Engine.lower
#print axioms TreeColors.PlotScale.fourteenthJump
#print axioms TreeColors.fifteenthEntry
#print axioms TreeColors.fifteenthWins
#print axioms TreeColors.Radix.represent
#print axioms TreeColors.Radix.unique
#print axioms TreeColors.Radix.raise
#print axioms TreeColors.Radix.respect
#print axioms TreeColors.Radix.stops
#print axioms TreeColors.Radix.ended
#print axioms TreeColors.Radix.superadd
#print axioms TreeColors.Radix.buysPow
#print axioms TreeColors.Radix.oneBig
#print axioms TreeColors.Radix.paysGroup
#print axioms TreeColors.Radix.lower
#print axioms TreeColors.PlotScale.fifteenthJump
#print axioms TreeColors.sixteenthEntry
#print axioms TreeColors.sixteenthWins
#print axioms TreeColors.Calculus.saturated
#print axioms TreeColors.Calculus.strong
#print axioms TreeColors.Calculus.attained
#print axioms TreeColors.Calculus.iterate
#print axioms TreeColors.Calculus.arrowWorks
#print axioms TreeColors.Calculus.exactClock
#print axioms TreeColors.Calculus.budget
#print axioms TreeColors.Calculus.timerRun
#print axioms TreeColors.Calculus.lower
#print axioms TreeColors.PlotScale.sixteenthJump
#print axioms TreeColors.seventeenthEntry
#print axioms TreeColors.seventeenthWins
#print axioms TreeColors.Census.exactCount
#print axioms TreeColors.Census.more
#print axioms TreeColors.Reactor.finite
#print axioms TreeColors.Reactor.well
#print axioms TreeColors.Reactor.stops
#print axioms TreeColors.Reactor.full
#print axioms TreeColors.Reactor.output
#print axioms TreeColors.Reactor.lower
#print axioms TreeColors.PlotScale.seventeenthJump
#print axioms TreeColors.eighteenthEntry
#print axioms TreeColors.eighteenthWins
#print axioms TreeColors.Alphabet.pairLine
#print axioms TreeColors.Alphabet.amplify
#print axioms TreeColors.Alphabet.hj
#print axioms TreeColors.Alphabet.multidimensional
#print axioms TreeColors.Alphabet.rich
#print axioms TreeColors.Alphabet.infinite
#print axioms TreeColors.Alphabet.exactRun
#print axioms TreeColors.Alphabet.extend
#print axioms TreeColors.Alphabet.fromRamsey
#print axioms TreeColors.PlotScale.eighteenthJump
#print axioms TreeColors.nineteenthEntry
#print axioms TreeColors.nineteenthWins
#print axioms TreeColors.Lot.product
#print axioms TreeColors.Lot.missed
#print axioms TreeColors.Lot.half
#print axioms TreeColors.Lot.required
#print axioms TreeColors.Suite.universal
#print axioms TreeColors.Suite.success
#print axioms TreeColors.Suite.rare
#print axioms TreeColors.Suite.need
#print axioms TreeColors.Suite.lower
#print axioms TreeColors.PlotScale.nineteenthJump
#print axioms TreeColors.twentiethEntry
#print axioms TreeColors.twentiethWins
#print axioms TreeColors.Ideals.well
#print axioms TreeColors.Ideals.shifted
#print axioms TreeColors.Ideals.cancel
#print axioms TreeColors.Ideals.incompatible
#print axioms TreeColors.Ideals.stabilizes
#print axioms TreeColors.Ideals.finiteBasis
#print axioms TreeColors.Ideals.exactRun
#print axioms TreeColors.Ideals.fromVectors
#print axioms TreeColors.PlotScale.twentiethJump
#print axioms TreeColors.twentyFirstEntry
#print axioms TreeColors.twentyFirstWins
#print axioms TreeColors.Wire.sendAll
#print axioms TreeColors.Wire.best
#print axioms TreeColors.Wire.allVotes
#print axioms TreeColors.Wire.convex
#print axioms TreeColors.Wire.index
#print axioms TreeColors.Wire.cost
#print axioms TreeColors.Wire.lower
#print axioms TreeColors.PlotScale.twentyFirstJump
#print axioms TreeColors.twentySecondEntry
#print axioms TreeColors.twentySecondWins
#print axioms TreeColors.Stair.outside
#print axioms TreeColors.Stair.maclagan
#print axioms TreeColors.Stair.exactRun
#print axioms TreeColors.Stair.three
#print axioms TreeColors.Stair.amplify
#print axioms TreeColors.Stair.dominate
#print axioms TreeColors.Stair.lower
#print axioms TreeColors.PlotScale.twentySecondJump
#print axioms TreeColors.twentyThirdEntry
#print axioms TreeColors.twentyThirdWins
#print axioms TreeColors.MatchBox.attained
#print axioms TreeColors.MatchBox.budget
#print axioms TreeColors.MatchBox.simulate
#print axioms TreeColors.MatchBox.allLines
#print axioms TreeColors.MatchBox.sound
#print axioms TreeColors.MatchBox.complete
#print axioms TreeColors.MatchBox.reduction
#print axioms TreeColors.PlotScale.twentyThirdJump
#print axioms TreeColors.twentyFourthEntry
#print axioms TreeColors.twentyFourthWins
#print axioms TreeColors.Vanish.attained
#print axioms TreeColors.Vanish.unique
#print axioms TreeColors.Vanish.budget
#print axioms TreeColors.Vanish.kill
#print axioms TreeColors.Vanish.survive
#print axioms TreeColors.Vanish.decode
#print axioms TreeColors.Vanish.exactCost
#print axioms TreeColors.Vanish.reduction
#print axioms TreeColors.PlotScale.twentyFourthJump
#print axioms TreeColors.twentyFifthEntry
#print axioms TreeColors.twentyFifthWins
#print axioms TreeColors.Mix.finite
#print axioms TreeColors.Mix.positive
#print axioms TreeColors.Mix.contract
#print axioms TreeColors.Mix.fair
#print axioms TreeColors.Mix.conjugate
#print axioms TreeColors.Mix.exactMix
#print axioms TreeColors.Mix.schedule
#print axioms TreeColors.Mix.attained
#print axioms TreeColors.Mix.lower
#print axioms TreeColors.PlotScale.twentyFifthJump
#print axioms TreeColors.twentySixthEntry
#print axioms TreeColors.twentySixthWins
#print axioms TreeColors.Orders.ordered
#print axioms TreeColors.Orders.exactRun
#print axioms TreeColors.Orders.aligned
#print axioms TreeColors.Orders.avoids
#print axioms TreeColors.Orders.forces
#print axioms TreeColors.Orders.below
#print axioms TreeColors.Orders.ranks
#print axioms TreeColors.Orders.packed
#print axioms TreeColors.Orders.lower
#print axioms TreeColors.PlotScale.twentySixthJump
#print axioms TreeColors.twentySeventhEntry
#print axioms TreeColors.twentySeventhWins
#print axioms TreeColors.KeySet.thin
#print axioms TreeColors.KeySet.oneChange
#print axioms TreeColors.KeySet.forced
#print axioms TreeColors.KeySet.criterion
#print axioms TreeColors.KeySet.erdosRado
#print axioms TreeColors.KeySet.renamed
#print axioms TreeColors.KeySet.exactRun
#print axioms TreeColors.KeySet.embeds
#print axioms TreeColors.KeySet.lower
#print axioms TreeColors.PlotScale.twentySeventhJump
#print axioms TreeColors.twentyEighthEntry
#print axioms TreeColors.twentyEighthWins
#print axioms TreeColors.Front.infinite
#print axioms TreeColors.Front.exactRun
#print axioms TreeColors.Front.first
#print axioms TreeColors.Front.second
#print axioms TreeColors.Front.compare
#print axioms TreeColors.Front.high
#print axioms TreeColors.Front.gainFormula
#print axioms TreeColors.Front.lower
#print axioms TreeColors.PlotScale.twentyEighthJump
#print axioms TreeColors.twentyNinthEntry
#print axioms TreeColors.twentyNinthWins
#print axioms TreeColors.Ratio.attained
#print axioms TreeColors.Ratio.relativelyPrime
#print axioms TreeColors.Ratio.budget
#print axioms TreeColors.Ratio.pushStep
#print axioms TreeColors.Ratio.quitStep
#print axioms TreeColors.Ratio.handles
#print axioms TreeColors.Ratio.terminal
#print axioms TreeColors.Ratio.resolve
#print axioms TreeColors.Ratio.lower
#print axioms TreeColors.PlotScale.twentyNinthJump
#print axioms TreeColors.thirtiethEntry
#print axioms TreeColors.thirtiethWins
#print axioms TreeColors.Cells.attained
#print axioms TreeColors.Cells.ruleOK
#print axioms TreeColors.Cells.pulse
#print axioms TreeColors.Cells.returns
#print axioms TreeColors.Cells.erase
#print axioms TreeColors.Cells.duration
#print axioms TreeColors.Cells.fast
#print axioms TreeColors.Cells.lower
#print axioms TreeColors.PlotScale.thirtiethJump
#print axioms TreeColors.thirtyFirstEntry
#print axioms TreeColors.thirtyFirstWins
#print axioms TreeColors.Mosaic.attained
#print axioms TreeColors.Mosaic.period
#print axioms TreeColors.Mosaic.wide
#print axioms TreeColors.Mosaic.column
#print axioms TreeColors.Mosaic.overlaps
#print axioms TreeColors.Mosaic.decoded
#print axioms TreeColors.Mosaic.replay
#print axioms TreeColors.Mosaic.history
#print axioms TreeColors.Mosaic.existsGrid
#print axioms TreeColors.Mosaic.lower
#print axioms TreeColors.PlotScale.thirtyFirstJump
#print axioms TreeColors.thirtySecondEntry
#print axioms TreeColors.thirtySecondWins
#print axioms TreeColors.Stone.extend
#print axioms TreeColors.Stone.smallest
#print axioms TreeColors.Stone.Compact.translate
#print axioms TreeColors.Stone.idempotent
#print axioms TreeColors.Stone.absorb
#print axioms TreeColors.Grove.branch
#print axioms TreeColors.Grove.infinite
#print axioms TreeColors.Grove.exactRun
#print axioms TreeColors.Grove.long
#print axioms TreeColors.Grove.lower
#print axioms TreeColors.PlotScale.thirtySecondJump
#print axioms TreeColors.thirtyThirdEntry
#print axioms TreeColors.thirtyThirdWins
#print axioms TreeColors.Dual.Partition.merge
#print axioms TreeColors.Dual.realize
#print axioms TreeColors.Dual.weave
#print axioms TreeColors.Dual.smooth
#print axioms TreeColors.Dual.advance
#print axioms TreeColors.Dual.fuse
#print axioms TreeColors.Dual.infinite
#print axioms TreeColors.Dual.exactRun
#print axioms TreeColors.Dual.chooseCuts
#print axioms TreeColors.Dual.fromRamsey
#print axioms TreeColors.Dual.lower
#print axioms TreeColors.PlotScale.thirtyThirdJump
#print axioms TreeColors.thirtyFourthEntry
#print axioms TreeColors.thirtyFourthWins
#print axioms TreeColors.Binary.single
#print axioms TreeColors.Binary.opens
#print axioms TreeColors.Binary.complete
#print axioms TreeColors.Binary.rigid
#print axioms TreeColors.Binary.geometric
#print axioms TreeColors.Binary.exactRun
#print axioms TreeColors.Binary.selectRows
#print axioms TreeColors.Binary.same
#print axioms TreeColors.Binary.fromRamsey
#print axioms TreeColors.Binary.lower
#print axioms TreeColors.PlotScale.thirtyFourthJump
#print axioms TreeColors.thirtyFifthEntry
#print axioms TreeColors.thirtyFifthWins
#print axioms TreeColors.Pipeline.readExpr
#print axioms TreeColors.Pipeline.decode
#print axioms TreeColors.Pipeline.unambiguous
#print axioms TreeColors.Pipeline.prefixCount
#print axioms TreeColors.Pipeline.upper
#print axioms TreeColors.Pipeline.exactQuantile
#print axioms TreeColors.Pipeline.charged
#print axioms TreeColors.Pipeline.sizePipeline
#print axioms TreeColors.Pipeline.compute
#print axioms TreeColors.Pipeline.deep
#print axioms TreeColors.Pipeline.lower
#print axioms TreeColors.PlotScale.thirtyFifthJump
#print axioms TreeColors.thirtySixthEntry
#print axioms TreeColors.thirtySixthWins
#print axioms TreeColors.Threshold.represent
#print axioms TreeColors.Threshold.exactRun
#print axioms TreeColors.Threshold.Poly.drop
#print axioms TreeColors.Threshold.necessary
#print axioms TreeColors.Threshold.exactParity
#print axioms TreeColors.Threshold.fits
#print axioms TreeColors.Threshold.oddRun
#print axioms TreeColors.Threshold.countdown
#print axioms TreeColors.Threshold.reads
#print axioms TreeColors.Threshold.depth
#print axioms TreeColors.Threshold.lower
#print axioms TreeColors.PlotScale.thirtySixthJump
#print axioms TreeColors.thirtySeventhEntry
#print axioms TreeColors.thirtySeventhWins
#print axioms TreeColors.Abelian.lift
#print axioms TreeColors.Abelian.exactRun
#print axioms TreeColors.Abelian.casesSpecial
#print axioms TreeColors.Abelian.preserve
#print axioms TreeColors.Abelian.number
#print axioms TreeColors.Abelian.enumerates
#print axioms TreeColors.Abelian.obstruct
#print axioms TreeColors.Abelian.play
#print axioms TreeColors.Abelian.length
#print axioms TreeColors.Abelian.lower
#print axioms TreeColors.PlotScale.thirtySeventhJump
#print axioms TreeColors.thirtyEighthEntry
#print axioms TreeColors.thirtyEighthWins
#print axioms TreeColors.Dyadic.current
#print axioms TreeColors.Dyadic.growth
#print axioms TreeColors.Dyadic.reduced
#print axioms TreeColors.Dyadic.nested
#print axioms TreeColors.Dyadic.attained
#print axioms TreeColors.Dyadic.incompatible
#print axioms TreeColors.Dyadic.separates
#print axioms TreeColors.Dyadic.firstCrossing
#print axioms TreeColors.Dyadic.delay
#print axioms TreeColors.Dyadic.lower
#print axioms TreeColors.Dyadic.refines
#print axioms TreeColors.Dyadic.test
#print axioms TreeColors.PlotScale.thirtyEighthJump
#print axioms TreeColors.thirtyNinthEntry
#print axioms TreeColors.thirtyNinthWins
#print axioms TreeColors.Series.gaps
#print axioms TreeColors.Series.noWays
#print axioms TreeColors.Series.leading
#print axioms TreeColors.Series.empty
#print axioms TreeColors.Series.distinct
#print axioms TreeColors.Series.detects
#print axioms TreeColors.Series.ceiling
#print axioms TreeColors.Series.exampleOrder
#print axioms TreeColors.Series.strongest
#print axioms TreeColors.Series.transcendence
#print axioms TreeColors.Series.lower
#print axioms TreeColors.PlotScale.thirtyNinthJump
#print axioms TreeColors.fortiethEntry
#print axioms TreeColors.fortiethWins
#print axioms TreeColors.Modes.optimum
#print axioms TreeColors.Modes.Span.project
#print axioms TreeColors.Modes.trim
#print axioms TreeColors.Modes.rowBound
#print axioms TreeColors.Modes.captured
#print axioms TreeColors.Modes.fraction
#print axioms TreeColors.Modes.error
#print axioms TreeColors.Modes.block
#print axioms TreeColors.Modes.walsh
#print axioms TreeColors.Modes.economical
#print axioms TreeColors.Modes.parityCost
#print axioms TreeColors.Modes.barrier
#print axioms TreeColors.PlotScale.fortiethJump
#print axioms TreeColors.fortyFirstEntry
#print axioms TreeColors.fortyFirstWins
#print axioms TreeColors.Stacks.lift
#print axioms TreeColors.Stacks.lifted
#print axioms TreeColors.Stacks.next
#print axioms TreeColors.Stacks.rule
#print axioms TreeColors.Stacks.slides
#print axioms TreeColors.Stacks.distribute
#print axioms TreeColors.Stacks.infinite
#print axioms TreeColors.FiniteDye.eventual
#print axioms TreeColors.Stacks.exactRun
#print axioms TreeColors.Stacks.single
#print axioms TreeColors.Stacks.extent
#print axioms TreeColors.Stacks.jump
#print axioms TreeColors.Stacks.lower
#print axioms TreeColors.PlotScale.fortyFirstJump
#print axioms TreeColors.fortySecondEntry
#print axioms TreeColors.fortySecondWins
#print axioms TreeColors.Relabel.mainTerm
#print axioms TreeColors.Relabel.subsequence
#print axioms TreeColors.Relabel.separate
#print axioms TreeColors.Relabel.stops
#print axioms TreeColors.Relabel.finiteBasis
#print axioms TreeColors.Relabel.exactRun
#print axioms TreeColors.Relabel.increases
#print axioms TreeColors.Relabel.inherited
#print axioms TreeColors.Relabel.fromRanks
#print axioms TreeColors.Relabel.lower
#print axioms TreeColors.PlotScale.fortySecondJump
#print axioms TreeColors.fortyThirdEntry
#print axioms TreeColors.fortyThirdWins
#print axioms TreeColors.Identity.telescope
#print axioms TreeColors.Identity.exactWidth
#print axioms TreeColors.Identity.equivalence
#print axioms TreeColors.Identity.directed
#print axioms TreeColors.Identity.toll
#print axioms TreeColors.Identity.deterministic
#print axioms TreeColors.Identity.budget
#print axioms TreeColors.Identity.full
#print axioms TreeColors.Identity.erase
#print axioms TreeColors.Identity.invoice
#print axioms TreeColors.Identity.lower
#print axioms TreeColors.PlotScale.fortyThirdJump
#print axioms TreeColors.fortyFourthEntry
#print axioms TreeColors.fortyFourthWins
#print axioms TreeColors.Intervals.lengths
#print axioms TreeColors.Intervals.common
#print axioms TreeColors.Intervals.upper
#print axioms TreeColors.Intervals.optimum
#print axioms TreeColors.Intervals.partition
#print axioms TreeColors.Intervals.threshold
#print axioms TreeColors.Intervals.snoc
#print axioms TreeColors.Intervals.exponential
#print axioms TreeColors.Intervals.obstruction
#print axioms TreeColors.Intervals.lower
#print axioms TreeColors.PlotScale.fortyFourthJump
#print axioms TreeColors.fortyFifthEntry
#print axioms TreeColors.fortyFifthWins
#print axioms TreeColors.Receipts.trivialCover
#print axioms TreeColors.Receipts.optimum
#print axioms TreeColors.Receipts.both
#print axioms TreeColors.Receipts.split
#print axioms TreeColors.Receipts.capacity
#print axioms TreeColors.Receipts.ratio
#print axioms TreeColors.Receipts.manyNeeded
#print axioms TreeColors.Receipts.bill
#print axioms TreeColors.Receipts.ample
#print axioms TreeColors.Receipts.immense
#print axioms TreeColors.Receipts.bits
#print axioms TreeColors.fortyFifthBits
#print axioms TreeColors.PlotScale.fortyFifthJump
#print axioms TreeColors.fortySixthEntry
#print axioms TreeColors.fortySixthWins
#print axioms TreeColors.Sand.stable
#print axioms TreeColors.Sand.room
#print axioms TreeColors.Sand.preserve
#print axioms TreeColors.Sand.tick
#print axioms TreeColors.Sand.done
#print axioms TreeColors.Sand.achieved
#print axioms TreeColors.Sand.slope
#print axioms TreeColors.Sand.exactCenter
#print axioms TreeColors.Sand.finalLog
#print axioms TreeColors.Sand.count
#print axioms TreeColors.Sand.least
#print axioms TreeColors.Sand.guarantee
#print axioms TreeColors.Sand.lower
#print axioms TreeColors.PlotScale.fortySixthJump
#print axioms TreeColors.fortySeventhEntry
#print axioms TreeColors.fortySeventhWins
#print axioms TreeColors.Dial.packed
#print axioms TreeColors.Dial.half
#print axioms TreeColors.Dial.smaller
#print axioms TreeColors.Dial.silence
#print axioms TreeColors.Dial.addition
#print axioms TreeColors.Dial.doubled
#print axioms TreeColors.Dial.lift
#print axioms TreeColors.Dial.sharp
#print axioms TreeColors.Dial.cancel
#print axioms TreeColors.Dial.first
#print axioms TreeColors.Dial.formula
#print axioms TreeColors.Dial.span
#print axioms TreeColors.Dial.great
#print axioms TreeColors.PlotScale.fortySeventhJump
#print axioms TreeColors.fortyEighthEntry
#print axioms TreeColors.fortyEighthWins
#print axioms TreeColors.Partite.relation
#print axioms TreeColors.Partite.link
#print axioms TreeColors.Partite.one
#print axioms TreeColors.Partite.allPairs
#print axioms TreeColors.Partite.initial
#print axioms TreeColors.Partite.sufficient
#print axioms TreeColors.Partite.least
#print axioms TreeColors.Partite.complete
#print axioms TreeColors.Partite.lower
#print axioms TreeColors.Partite.crossing
#print axioms TreeColors.Partite.perPart
#print axioms TreeColors.Partite.product
#print axioms TreeColors.PlotScale.fortyEighthJump
#print axioms TreeColors.fortyNinthEntry
#print axioms TreeColors.fortyNinthWins
#print axioms TreeColors.Capital.localBound
#print axioms TreeColors.Capital.block
#print axioms TreeColors.Capital.charge
#print axioms TreeColors.Capital.mean
#print axioms TreeColors.Capital.tight
#print axioms TreeColors.Capital.certain
#print axioms TreeColors.Capital.play
#print axioms TreeColors.Capital.burn
#print axioms TreeColors.Capital.alive
#print axioms TreeColors.Capital.massBound
#print axioms TreeColors.Capital.secured
#print axioms TreeColors.Capital.monotone
#print axioms TreeColors.Capital.attained
#print axioms TreeColors.Capital.upper
#print axioms TreeColors.Capital.overlap
#print axioms TreeColors.Capital.bracket
#print axioms TreeColors.Capital.forced
#print axioms TreeColors.PlotScale.fortyNinthJump
#print axioms TreeColors.fiftiethEntry
#print axioms TreeColors.fiftiethWins
#print axioms TreeColors.PET.origin
#print axioms TreeColors.PET.higher
#print axioms TreeColors.PET.monomial
#print axioms TreeColors.PET.retain
#print axioms TreeColors.PET.strip
#print axioms TreeColors.PET.principle
#print axioms TreeColors.PET.table
#print axioms TreeColors.PET.focus
#print axioms TreeColors.PET.key
#print axioms TreeColors.PET.powers
#print axioms TreeColors.Powers.recurrence
#print axioms TreeColors.Powers.rich
#print axioms TreeColors.Powers.infinite
#print axioms TreeColors.Powers.uniform
#print axioms TreeColors.Powers.least
#print axioms TreeColors.Powers.obstruction
#print axioms TreeColors.Powers.lower
#print axioms TreeColors.PlotScale.fiftiethJump
#print axioms TreeColors.fiftyFirstEntry
#print axioms TreeColors.fiftyFirstWins
#print axioms TreeColors.Sensors.visible
#print axioms TreeColors.Sensors.residue
#print axioms TreeColors.Sensors.apart
#print axioms TreeColors.Sensors.begins
#print axioms TreeColors.Sensors.dist
#print axioms TreeColors.Sensors.enough
#print axioms TreeColors.Sensors.line
#print axioms TreeColors.Sensors.budget
#print axioms TreeColors.Sensors.diagonal
#print axioms TreeColors.Sensors.necessary
#print axioms TreeColors.Sensors.sharp
#print axioms TreeColors.Sensors.rigid
#print axioms TreeColors.Sensors.huge
#print axioms TreeColors.PlotScale.fiftyFirstJump
#print axioms TreeColors.fiftySecondEntry
#print axioms TreeColors.fiftySecondWins
#print axioms TreeColors.Plans.inevitable
#print axioms TreeColors.Plans.naturals
#print axioms TreeColors.Plans.tagged
#print axioms TreeColors.Plans.point
#print axioms TreeColors.Plans.lift
#print axioms TreeColors.Plans.arrays
#print axioms TreeColors.Plans.optimum
#print axioms TreeColors.Plans.fork
#print axioms TreeColors.Plans.reflect
#print axioms TreeColors.Plans.test
#print axioms TreeColors.Plans.payload
#print axioms TreeColors.Plans.lower
#print axioms TreeColors.PlotScale.fiftySecondJump
#print axioms TreeColors.fiftyThirdEntry
#print axioms TreeColors.fiftyThirdWins
#print axioms TreeColors.Reset.long
#print axioms TreeColors.Reset.final
#print axioms TreeColors.Reset.vanish
#print axioms TreeColors.Reset.binary
#print axioms TreeColors.Reset.fixed
#print axioms TreeColors.Reset.odd
#print axioms TreeColors.Reset.lengthBound
#print axioms TreeColors.Reset.exactTime
#print axioms TreeColors.Reset.sharp
#print axioms TreeColors.Reset.ample
#print axioms TreeColors.Reset.lower
#print axioms TreeColors.PlotScale.fiftyThirdJump
#print axioms TreeColors.fiftyFourthEntry
#print axioms TreeColors.fiftyFourthWins
#print axioms TreeColors.Chorus.cycle
#print axioms TreeColors.Chorus.short
#print axioms TreeColors.Chorus.bound
#print axioms TreeColors.Chorus.addOne
#print axioms TreeColors.Chorus.next
#print axioms TreeColors.Chorus.minimal
#print axioms TreeColors.Chorus.possible
#print axioms TreeColors.Chorus.sharp
#print axioms TreeColors.Chorus.lower
#print axioms TreeColors.PlotScale.fiftyFourthJump
#print axioms TreeColors.fiftyFifthEntry
#print axioms TreeColors.fiftyFifthWins
#print axioms TreeColors.Revision.determinate
#print axioms TreeColors.Revision.charge
#print axioms TreeColors.Revision.settles
#print axioms TreeColors.Revision.ceiling
#print axioms TreeColors.Revision.economical
#print axioms TreeColors.Revision.force
#print axioms TreeColors.Revision.necessary
#print axioms TreeColors.Revision.realize
#print axioms TreeColors.Revision.optimal
#print axioms TreeColors.Revision.lower
#print axioms TreeColors.PlotScale.fiftyFifthJump
#print axioms TreeColors.fiftySixthEntry
#print axioms TreeColors.fiftySixthWins
#print axioms TreeColors.Register.translate
#print axioms TreeColors.Register.chinese
#print axioms TreeColors.Register.encode
#print axioms TreeColors.Register.capture
#print axioms TreeColors.Register.localRule
#print axioms TreeColors.Register.build
#print axioms TreeColors.Register.existsCode
#print axioms TreeColors.Register.inspect
#print axioms TreeColors.Register.lower
#print axioms TreeColors.PlotScale.fiftySixthJump
#print axioms TreeColors.fiftySeventhEntry
#print axioms TreeColors.fiftySeventhWins
#print axioms TreeColors.Octahedron.twice
#print axioms TreeColors.Octahedron.chainMap
#print axioms TreeColors.Octahedron.support
#print axioms TreeColors.Octahedron.distinct
#print axioms TreeColors.Octahedron.antipodal
#print axioms TreeColors.Octahedron.closed
#print axioms TreeColors.Octahedron.degree
#print axioms TreeColors.Octahedron.tucker
#print axioms TreeColors.Channels.rule
#print axioms TreeColors.Channels.lower
#print axioms TreeColors.Channels.achieves
#print axioms TreeColors.Channels.exactCount
#print axioms TreeColors.Channels.many
#print axioms TreeColors.PlotScale.fiftySeventhJump
#print axioms TreeColors.fiftyEighthEntry
#print axioms TreeColors.fiftyEighthWins
#print axioms TreeColors.Bid.forget
#print axioms TreeColors.Bid.universal
#print axioms TreeColors.Bid.replace
#print axioms TreeColors.Bid.strategies
#print axioms TreeColors.Bid.defense
#print axioms TreeColors.Bid.ceiling
#print axioms TreeColors.Bid.cheap
#print axioms TreeColors.Bid.check
#print axioms TreeColors.Bid.delay
#print axioms TreeColors.Bid.tick
#print axioms TreeColors.Bid.precise
#print axioms TreeColors.Bid.unbounded
#print axioms TreeColors.Bid.price
#print axioms TreeColors.Bid.lower
#print axioms TreeColors.PlotScale.fiftyEighthJump
#print axioms TreeColors.fiftyNinthEntry
#print axioms TreeColors.fiftyNinthWins
#print axioms TreeColors.Incidence.force
#print axioms TreeColors.Incidence.best
#print axioms TreeColors.Incidence.ports
#print axioms TreeColors.Incidence.onto
#print axioms TreeColors.Incidence.reflect
#print axioms TreeColors.Incidence.fixed
#print axioms TreeColors.Incidence.anchor
#print axioms TreeColors.Incidence.dataCell
#print axioms TreeColors.Incidence.packed
#print axioms TreeColors.Incidence.payload
#print axioms TreeColors.Incidence.extra
#print axioms TreeColors.Incidence.lower
#print axioms TreeColors.PlotScale.fiftyNinthJump
#print axioms TreeColors.sixtiethEntry
#print axioms TreeColors.sixtiethWins
#print axioms TreeColors.OpenSet.fusion
#print axioms TreeColors.OpenSet.large
#print axioms TreeColors.OpenSet.yes
#print axioms TreeColors.OpenSet.no
#print axioms TreeColors.OpenSet.galvin
#print axioms TreeColors.Beacons.visible
#print axioms TreeColors.Beacons.first
#print axioms TreeColors.Beacons.forced
#print axioms TreeColors.Beacons.detects
#print axioms TreeColors.Beacons.fast
#print axioms TreeColors.Beacons.lower
#print axioms TreeColors.PlotScale.sixtiethJump
#print axioms TreeColors.sixtyFirstEntry
#print axioms TreeColors.sixtyFirstWins
#print axioms TreeColors.Dice.fair
#print axioms TreeColors.Dice.nonsingular
#print axioms TreeColors.Dice.top
#print axioms TreeColors.Dice.product
#print axioms TreeColors.Dice.roots
#print axioms TreeColors.Dice.triangle
#print axioms TreeColors.Dice.count
#print axioms TreeColors.Dice.oneDim
#print axioms TreeColors.Dice.multiples
#print axioms TreeColors.Dice.best
#print axioms TreeColors.Dice.lower
#print axioms TreeColors.PlotScale.sixtyFirstJump
#print axioms TreeColors.sixtySecondEntry
#print axioms TreeColors.sixtySecondWins
#print axioms TreeColors.Lamps.inject
#print axioms TreeColors.Lamps.undo
#print axioms TreeColors.Lamps.redo
#print axioms TreeColors.Lamps.cancel
#print axioms TreeColors.Lamps.restore
#print axioms TreeColors.Lamps.attain
#print axioms TreeColors.Lamps.unitCost
#print axioms TreeColors.Lamps.trip
#print axioms TreeColors.Lamps.optimal
#print axioms TreeColors.Lamps.plain
#print axioms TreeColors.Lamps.advance
#print axioms TreeColors.Lamps.valid
#print axioms TreeColors.Lamps.sharp
#print axioms TreeColors.Lamps.dominates
#print axioms TreeColors.Lamps.lower
#print axioms TreeColors.PlotScale.sixtySecondJump
#print axioms TreeColors.sixtyThirdEntry
#print axioms TreeColors.sixtyThirdWins
#print axioms TreeColors.PrefixOrder.normal
#print axioms TreeColors.PrefixOrder.square
#print axioms TreeColors.PrefixOrder.odd
#print axioms TreeColors.PrefixOrder.halves
#print axioms TreeColors.PrefixOrder.power
#print axioms TreeColors.PrefixOrder.bounded
#print axioms TreeColors.PrefixOrder.pairs
#print axioms TreeColors.PrefixOrder.exactOrder
#print axioms TreeColors.PrefixOrder.gates
#print axioms TreeColors.PrefixOrder.high
#print axioms TreeColors.PrefixOrder.attained
#print axioms TreeColors.PrefixOrder.form
#print axioms TreeColors.PrefixOrder.lower
#print axioms TreeColors.PlotScale.sixtyThirdJump
#print axioms TreeColors.sixtyFourthEntry
#print axioms TreeColors.sixtyFourthWins
#print axioms TreeColors.Boundary.ordered
#print axioms TreeColors.Boundary.merge
#print axioms TreeColors.Boundary.boundary
#print axioms TreeColors.Boundary.lowerBound
#print axioms TreeColors.Boundary.price
#print axioms TreeColors.Boundary.envelope
#print axioms TreeColors.Boundary.shaped
#print axioms TreeColors.Boundary.equal
#print axioms TreeColors.Boundary.saturated
#print axioms TreeColors.Boundary.slice
#print axioms TreeColors.Boundary.sharp
#print axioms TreeColors.PlotScale.sixtyFourthJump
#print axioms TreeColors.sixtyFifthEntry
#print axioms TreeColors.sixtyFifthWins
#print axioms TreeColors.Signals.unique
#print axioms TreeColors.Signals.bounded
#print axioms TreeColors.Signals.attained
#print axioms TreeColors.Signals.charge
#print axioms TreeColors.Signals.replaceRun
#print axioms TreeColors.Signals.shift
#print axioms TreeColors.Signals.next
#print axioms TreeColors.Signals.escapes
#print axioms TreeColors.Signals.freeze
#print axioms TreeColors.Signals.pulse
#print axioms TreeColors.Signals.jump
#print axioms TreeColors.Signals.above
#print axioms TreeColors.Signals.lower
#print axioms TreeColors.PlotScale.sixtyFifthJump
#print axioms TreeColors.sixtySixthEntry
#print axioms TreeColors.sixtySixthWins
#print axioms TreeColors.Pairs.Link.inject
#print axioms TreeColors.Pairs.Link.onto
#print axioms TreeColors.Pairs.Link.fixed
#print axioms TreeColors.Pairs.remaining
#print axioms TreeColors.Pairs.complete
#print axioms TreeColors.Pairs.factor
#print axioms TreeColors.Pairs.forced
#print axioms TreeColors.Pairs.grow
#print axioms TreeColors.Pairs.construct
#print axioms TreeColors.Pairs.sharp
#print axioms TreeColors.Pairs.far
#print axioms TreeColors.PlotScale.sixtySixthJump
#print axioms TreeColors.sixtySeventhEntry
#print axioms TreeColors.sixtySeventhWins
#print axioms TreeColors.Positions.signature
#print axioms TreeColors.Positions.often
#print axioms TreeColors.Positions.compare
#print axioms TreeColors.Positions.append
#print axioms TreeColors.Positions.erdosRado
#print axioms TreeColors.Positions.longEnough
#print axioms TreeColors.Positions.transfer
#print axioms TreeColors.Positions.exactRun
#print axioms TreeColors.Positions.atPos
#print axioms TreeColors.Positions.plain
#print axioms TreeColors.Positions.hard
#print axioms TreeColors.Positions.lower
#print axioms TreeColors.PlotScale.sixtySeventhJump
#print axioms TreeColors.sixtyEighthEntry
#print axioms TreeColors.sixtyEighthWins
#print axioms TreeColors.Reciprocals.average
#print axioms TreeColors.Reciprocals.weighted
#print axioms TreeColors.Reciprocals.exchange
#print axioms TreeColors.Reciprocals.divides
#print axioms TreeColors.Reciprocals.gap
#print axioms TreeColors.Reciprocals.account
#print axioms TreeColors.Reciprocals.legal
#print axioms TreeColors.Reciprocals.attained
#print axioms TreeColors.Reciprocals.curtiss
#print axioms TreeColors.Reciprocals.sharp
#print axioms TreeColors.PlotScale.sixtyEighthJump
#print axioms TreeColors.sixtyNinthEntry
#print axioms TreeColors.sixtyNinthWins
#print axioms TreeColors.Wave.upper
#print axioms TreeColors.Wave.decreases
#print axioms TreeColors.Wave.half
#print axioms TreeColors.Wave.spectrum
#print axioms TreeColors.Wave.squareOff
#print axioms TreeColors.Wave.freq
#print axioms TreeColors.Wave.last
#print axioms TreeColors.Wave.dbl
#print axioms TreeColors.Wave.rising
#print axioms TreeColors.Wave.positive
#print axioms TreeColors.Wave.flatten
#print axioms TreeColors.Wave.uniform
#print axioms TreeColors.Wave.neverRise
#print axioms TreeColors.Wave.exactDrop
#print axioms TreeColors.Wave.necessary
#print axioms TreeColors.Wave.sharp
#print axioms TreeColors.PlotScale.sixtyNinthJump
#print axioms TreeColors.seventiethEntry
#print axioms TreeColors.seventiethWins
#print axioms TreeColors.Quotes.gain
#print axioms TreeColors.Quotes.charge
#print axioms TreeColors.Quotes.wait
#print axioms TreeColors.Quotes.up
#print axioms TreeColors.Quotes.count
#print axioms TreeColors.Quotes.second
#print axioms TreeColors.Quotes.liftLevel
#print axioms TreeColors.Quotes.large
#print axioms TreeColors.Quotes.order
#print axioms TreeColors.Quotes.double
#print axioms TreeColors.Quotes.lower
#print axioms TreeColors.PlotScale.seventiethJump
#print axioms TreeColors.seventyFirstEntry
#print axioms TreeColors.seventyFirstWins
#print axioms TreeColors.Loops.take
#print axioms TreeColors.Loops.size
#print axioms TreeColors.Loops.finish
#print axioms TreeColors.Loops.full
#print axioms TreeColors.Loops.sharp
#print axioms TreeColors.Loops.lower
#print axioms TreeColors.PlotScale.seventyFirstJump
#print axioms TreeColors.seventySecondEntry
#print axioms TreeColors.seventySecondWins
#print axioms TreeColors.Queue.restrictions
#print axioms TreeColors.Queue.stable
#print axioms TreeColors.Queue.optimum
#print axioms TreeColors.Queue.fake
#print axioms TreeColors.Queue.rigid
#print axioms TreeColors.Queue.cutoff
#print axioms TreeColors.Queue.cascade
#print axioms TreeColors.Queue.high
#print axioms TreeColors.Queue.lower
#print axioms TreeColors.PlotScale.seventySecondJump
#print axioms TreeColors.seventyThirdEntry
#print axioms TreeColors.seventyThirdWins
#print axioms TreeColors.Shifts.step
#print axioms TreeColors.Shifts.reduce
#print axioms TreeColors.Shifts.sort
#print axioms TreeColors.Shifts.lift
#print axioms TreeColors.Shifts.fit
#print axioms TreeColors.Shifts.place
#print axioms TreeColors.Shifts.extra
#print axioms TreeColors.Shifts.existsStage
#print axioms TreeColors.Shifts.sharp
#print axioms TreeColors.Shifts.subsets
#print axioms TreeColors.Shifts.exponential
#print axioms TreeColors.Shifts.lower
#print axioms TreeColors.PlotScale.seventyThirdJump
#print axioms TreeColors.seventyFourthEntry
#print axioms TreeColors.seventyFourthWins
#print axioms TreeColors.Lattice.intersect
#print axioms TreeColors.Lattice.first
#print axioms TreeColors.Lattice.second
#print axioms TreeColors.Lattice.forced
#print axioms TreeColors.Lattice.required
#print axioms TreeColors.Lattice.sharp
#print axioms TreeColors.Lattice.lower
#print axioms TreeColors.PlotScale.seventyFourthJump
#print axioms TreeColors.seventyFifthEntry
#print axioms TreeColors.seventyFifthWins
#print axioms TreeColors.Borels.keep
#print axioms TreeColors.Borels.avoid
#print axioms TreeColors.Borels.union
#print axioms TreeColors.Borels.allCodes
#print axioms TreeColors.Borels.ramsey
#print axioms TreeColors.PlotScale.exceedsF
#print axioms TreeColors.PlotScale.orderedRows
#print axioms TreeColors.PlotScale.group
#print axioms TreeColors.Echo.measurable
#print axioms TreeColors.Echo.chosen
#print axioms TreeColors.Echo.jump
#print axioms TreeColors.Echo.dominating
#print axioms TreeColors.Echo.deep
#print axioms TreeColors.Echo.lower
#print axioms TreeColors.PlotScale.seventyFifthJump
#print axioms TreeColors.Certificate.chain075

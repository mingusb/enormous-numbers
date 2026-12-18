import ChartArithmetic0
import ChartPorts0
import ChartPorts14
import ChartContainers0
import ChartDevices0
import ChartDevices40
import ChartDevices80
import ChartDevices120
import ChartDevices158
import ChartDevices198
import ChartDevices229
import ChartDevices257

namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

namespace Chart

theorem arithmeticStock : Inventory Dovetail.Code.arithmetic := by
  apply assemble 23 arithmetic0
  exact done

theorem portsStock : Inventory Dovetail.Code.ports := by
  apply assemble 14 ports0
  apply continueAt 14 10 ports14
  exact done

theorem containersStock : Inventory Dovetail.Code.containers := by
  apply assemble 22 containers0
  exact done

theorem devicesStock : Inventory Dovetail.Code.devices := by
  apply assemble 40 devices0
  apply continueAt 40 40 devices40
  apply continueAt 80 40 devices80
  apply continueAt 120 38 devices120
  apply continueAt 158 40 devices158
  apply continueAt 198 31 devices198
  apply continueAt 229 28 devices229
  apply continueAt 257 10 devices257
  exact done

end Chart

end
end ReturnLaw.Clock

import LC18PivotSealBase

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem cut000 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^72) := by
  intro hu hv hw
  have ew : w = none := singleton 72 rfl hw
  subst w
  exact rejectDead g 2 2 24 (by decide) (by decide) (by rfl)

theorem cut001 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^0) := by
  intro hu hv hw
  have ew : w = (some (false,false,0)) := singleton 0 rfl hw
  subst w
  exact repeated g 2 2 25 23 (by decide) (by decide) (by decide) (0,85,0) (by rfl) (by rfl)

theorem cut002 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^4) := by
  intro hu hv hw
  have ew : w = (some (false,false,1)) := singleton 4 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut003 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^5) := by
  intro hu hv hw
  have ew : w = (some (true,false,1)) := singleton 5 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut004 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^6) := by
  intro hu hv hw
  have ew : w = (some (false,true,1)) := singleton 6 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut005 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^7) := by
  intro hu hv hw
  have ew : w = (some (true,true,1)) := singleton 7 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut006 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^16) := by
  intro hu hv hw
  have ew : w = (some (false,false,4)) := singleton 16 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut007 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^18) := by
  intro hu hv hw
  have ew : w = (some (false,true,4)) := singleton 18 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut008 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^19) := by
  intro hu hv hw
  have ew : w = (some (true,true,4)) := singleton 19 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut009 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^14) := by
  intro hu hv hw
  have ew : w = (some (false,true,3)) := singleton 14 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut010 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^72) allChoices allChoices := by
  intro hu hv hw
  have eu : u = none := singleton 72 rfl hu
  subst u
  exact rejectDead g 4 3 37 (by decide) (by decide) (by rfl)

theorem cut011 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^4) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,1)) := singleton 4 rfl hu
  subst u
  exact rejectDead g 4 3 38 (by decide) (by decide) (by rfl)

theorem cut012 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^5) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,1)) := singleton 5 rfl hu
  subst u
  exact rejectDead g 4 3 38 (by decide) (by decide) (by rfl)

theorem cut013 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^16) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,4)) := singleton 16 rfl hu
  subst u
  exact rejectDead g 4 3 39 (by decide) (by decide) (by rfl)

theorem cut014 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^66) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,16)) := singleton 66 rfl hu
  subst u
  exact repeated g 4 2 39 37 (by decide) (by decide) (by decide) (16,26,14) (by rfl) (by rfl)

theorem cut015 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^69) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,17)) := singleton 69 rfl hu
  subst u
  exact repeated g 4 2 41 37 (by decide) (by decide) (by decide) (16,26,14) (by rfl) (by rfl)

theorem cut016 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^30) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,7)) := singleton 30 rfl hu
  subst u
  exact rejectRay g 4 3 43 1 true 0 1 (12,1678,0) (12,3357,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut017 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^31) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,7)) := singleton 31 rfl hu
  subst u
  exact rejectRay g 4 3 43 1 true 0 1 (12,1710,0) (12,3421,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut018 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^38) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,9)) := singleton 38 rfl hu
  subst u
  exact rejectRay g 4 3 43 1 true 0 1 (12,1694,0) (12,3389,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut019 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^39) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,9)) := singleton 39 rfl hu
  subst u
  exact rejectRay g 4 3 43 1 true 0 1 (12,1726,0) (12,3453,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut020 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^64) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,16)) := singleton 64 rfl hu
  subst u
  exact rejectRay g 4 3 43 1 false 0 1 (16,0,1942) (16,0,3884) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut021 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^65) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,16)) := singleton 65 rfl hu
  subst u
  exact rejectRay g 4 3 43 1 false 0 1 (16,0,2046) (16,0,4094) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut022 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^34) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,8)) := singleton 34 rfl hu
  subst u
  exact rejectRay g 4 3 44 1 true 0 1 (13,3388,0) (13,6777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut023 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^35) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,8)) := singleton 35 rfl hu
  subst u
  exact rejectRay g 4 3 44 1 true 0 1 (13,3452,0) (13,6905,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut024 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^70) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,17)) := singleton 70 rfl hu
  subst u
  exact rejectRay g 4 3 44 1 true 0 1 (13,3388,0) (13,6777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut025 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^71) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,17)) := singleton 71 rfl hu
  subst u
  exact rejectRay g 4 3 44 1 true 0 1 (13,3452,0) (13,6905,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut026 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^61) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,15)) := singleton 61 rfl hu
  subst u
  exact repeated g 4 2 46 38 (by decide) (by decide) (by decide) (15,13,30) (by rfl) (by rfl)

theorem cut027 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^29) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,7)) := singleton 29 rfl hu
  subst u
  exact rejectRay g 4 3 46 1 true 0 1 (13,3452,0) (13,6905,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut028 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^42) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,10)) := singleton 42 rfl hu
  subst u
  exact rejectRay g 4 3 46 1 true 0 1 (13,3368,0) (13,6737,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut029 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^43) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,10)) := singleton 43 rfl hu
  subst u
  exact rejectRay g 4 3 46 1 true 0 1 (13,3450,0) (13,6901,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut030 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^25) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,6)) := singleton 25 rfl hu
  subst u
  exact rejectRay g 4 3 47 1 true 0 1 (12,1662,0) (12,3325,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut031 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^63) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,15)) := singleton 63 rfl hu
  subst u
  exact repeated g 4 2 48 38 (by decide) (by decide) (by decide) (15,53,7) (by rfl) (by rfl)

theorem cut032 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^26) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,6)) := singleton 26 rfl hu
  subst u
  exact rejectRay g 4 3 48 1 true 0 1 (13,3452,0) (13,6905,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut033 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^6) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,1)) := singleton 6 rfl hu
  subst u
  exact rejectDead g 2 4 50 (by decide) (by decide) (by rfl)

theorem cut034 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^7) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,1)) := singleton 7 rfl hu
  subst u
  exact rejectDead g 2 4 50 (by decide) (by decide) (by rfl)

theorem cut035 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^27) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,6)) := singleton 27 rfl hu
  subst u
  exact rejectRay g 4 3 49 1 true 0 1 (12,1662,0) (12,3325,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut036 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^67) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,16)) := singleton 67 rfl hu
  subst u
  exact rejectRay g 4 3 47 3 false 0 1 (16,1,511) (16,1,1023) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut037 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^2) := by
  intro hu hv hw
  have ew : w = (some (false,true,0)) := singleton 2 rfl hw
  subst w
  exact rejectRay g 2 3 48 2 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut038 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^3) := by
  intro hu hv hw
  have ew : w = (some (true,true,0)) := singleton 3 rfl hw
  subst w
  exact rejectRay g 2 3 48 2 true 0 2 (0,173,0) (0,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut039 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^33) := by
  intro hu hv hw
  have ew : w = (some (true,false,8)) := singleton 33 rfl hw
  subst w
  exact rejectRay g 2 3 46 4 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut040 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^46) := by
  intro hu hv hw
  have ew : w = (some (false,true,11)) := singleton 46 rfl hw
  subst w
  exact rejectRay g 2 3 49 1 true 0 1 (11,346,0) (11,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut041 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^47) := by
  intro hu hv hw
  have ew : w = (some (true,true,11)) := singleton 47 rfl hw
  subst w
  exact rejectRay g 2 3 49 1 true 0 1 (11,346,0) (11,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut042 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^18) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,4)) := singleton 18 rfl hu
  subst u
  exact rejectDead g 2 4 51 (by decide) (by decide) (by rfl)

theorem cut043 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^19) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,4)) := singleton 19 rfl hu
  subst u
  exact rejectDead g 2 4 51 (by decide) (by decide) (by rfl)

theorem cut044 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^33) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,8)) := singleton 33 rfl hu
  subst u
  exact rejectRay g 4 3 50 1 true 0 1 (13,3452,0) (13,6905,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut045 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^45) := by
  intro hu hv hw
  have ew : w = (some (true,false,11)) := singleton 45 rfl hw
  subst w
  exact rejectRay g 3 2 37 14 true 1 3 (11,26,7) (11,106,7) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut046 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^48) := by
  intro hu hv hw
  have ew : w = (some (false,false,12)) := singleton 48 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (12,173,0) (12,347,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut047 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^50) := by
  intro hu hv hw
  have ew : w = (some (false,true,12)) := singleton 50 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (12,692,0) (12,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut048 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^51) := by
  intro hu hv hw
  have ew : w = (some (true,true,12)) := singleton 51 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (12,693,0) (12,1387,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut049 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^52) := by
  intro hu hv hw
  have ew : w = (some (false,false,13)) := singleton 52 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (13,173,0) (13,347,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut050 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^54) := by
  intro hu hv hw
  have ew : w = (some (false,true,13)) := singleton 54 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut051 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^55) := by
  intro hu hv hw
  have ew : w = (some (true,true,13)) := singleton 55 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (13,693,0) (13,1387,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut052 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^68) := by
  intro hu hv hw
  have ew : w = (some (false,false,17)) := singleton 68 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut053 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^70) := by
  intro hu hv hw
  have ew : w = (some (false,true,17)) := singleton 70 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut054 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^71) := by
  intro hu hv hw
  have ew : w = (some (true,true,17)) := singleton 71 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 3 (0,173,0) (0,1386,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut055 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^14) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,3)) := singleton 14 rfl hu
  subst u
  exact rejectDead g 2 4 52 (by decide) (by decide) (by rfl)

theorem cut056 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^58) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,14)) := singleton 58 rfl hu
  subst u
  exact repeated g 4 2 52 40 (by decide) (by decide) (by decide) (15,53,7) (by rfl) (by rfl)

theorem cut057 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^36) := by
  intro hu hv hw
  have ew : w = (some (false,false,9)) := singleton 36 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,346,0) (12,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut058 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^38) := by
  intro hu hv hw
  have ew : w = (some (false,true,9)) := singleton 38 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,1384,0) (12,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut059 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^39) := by
  intro hu hv hw
  have ew : w = (some (true,true,9)) := singleton 39 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,1386,0) (12,2773,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut060 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^40) := by
  intro hu hv hw
  have ew : w = (some (false,false,10)) := singleton 40 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,346,0) (13,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut061 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^42) := by
  intro hu hv hw
  have ew : w = (some (false,true,10)) := singleton 42 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,1384,0) (13,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut062 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^43) := by
  intro hu hv hw
  have ew : w = (some (true,true,10)) := singleton 43 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,1386,0) (13,2773,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut063 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^61) := by
  intro hu hv hw
  have ew : w = (some (true,false,15)) := singleton 61 rfl hw
  subst w
  exact rejectRay g 2 3 46 6 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut064 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^62) := by
  intro hu hv hw
  have ew : w = (some (false,true,15)) := singleton 62 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut065 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^32) := by
  intro hu hv hw
  have ew : w = (some (false,false,8)) := singleton 32 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut066 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^34) := by
  intro hu hv hw
  have ew : w = (some (false,true,8)) := singleton 34 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,2768,0) (13,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut067 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^35) := by
  intro hu hv hw
  have ew : w = (some (true,true,8)) := singleton 35 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut068 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^28) := by
  intro hu hv hw
  have ew : w = (some (false,false,7)) := singleton 28 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,1384,0) (13,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut069 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^30) := by
  intro hu hv hw
  have ew : w = (some (false,true,7)) := singleton 30 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,5536,0) (13,11073,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut070 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^31) := by
  intro hu hv hw
  have ew : w = (some (true,true,7)) := singleton 31 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,5544,0) (13,11089,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut071 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^24) := by
  intro hu hv hw
  have ew : w = (some (false,false,6)) := singleton 24 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,690,0) (12,1381,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut072 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^27) := by
  intro hu hv hw
  have ew : w = (some (true,true,6)) := singleton 27 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,2770,0) (12,5541,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut073 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^29) := by
  intro hu hv hw
  have ew : w = (some (true,false,7)) := singleton 29 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut074 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^60) := by
  intro hu hv hw
  have ew : w = (some (false,false,15)) := singleton 60 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut075 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^63) := by
  intro hu hv hw
  have ew : w = (some (true,true,15)) := singleton 63 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut076 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^25) := by
  intro hu hv hw
  have ew : w = (some (true,false,6)) := singleton 25 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (12,1382,0) (12,2765,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut077 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^26) := by
  intro hu hv hw
  have ew : w = (some (false,true,6)) := singleton 26 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut078 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^56) := by
  intro hu hv hw
  have ew : w = (some (false,false,14)) := singleton 56 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,1388,0) (13,2777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut079 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^58) := by
  intro hu hv hw
  have ew : w = (some (false,true,14)) := singleton 58 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut080 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^59) := by
  intro hu hv hw
  have ew : w = (some (true,true,14)) := singleton 59 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut081 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^22) := by
  intro hu hv hw
  have ew : w = (some (false,true,5)) := singleton 22 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut082 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^20) := by
  intro hu hv hw
  have ew : w = (some (false,false,5)) := singleton 20 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (12,342,0) (12,685,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut083 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^23) := by
  intro hu hv hw
  have ew : w = (some (true,true,5)) := singleton 23 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (12,1382,0) (12,2765,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut084 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^1) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,0)) := singleton 1 rfl hu
  subst u
  exact rejectDelay g 4 3 38 3 4 36 0 (0,13,62) (by rfl) (by rfl) (by decide) (by decide) (Or.inr (fun eq => (by decide : ((3,0,247) : Packed) ≠ word 3 4) (Option.some.inj eq)))

theorem cut085 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^48) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,12)) := singleton 48 rfl hu
  subst u
  exact rejectRay g 3 4 75 1 true 0 1 (12,429,0) (12,859,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut086 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^50) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,12)) := singleton 50 rfl hu
  subst u
  exact rejectRay g 3 4 75 1 true 0 1 (12,1716,0) (12,3433,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut087 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^51) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,12)) := singleton 51 rfl hu
  subst u
  exact rejectRay g 3 4 75 1 true 0 1 (12,1717,0) (12,3435,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut088 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^52) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,13)) := singleton 52 rfl hu
  subst u
  exact rejectRay g 3 4 75 1 true 0 1 (13,429,0) (13,859,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut089 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^54) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,13)) := singleton 54 rfl hu
  subst u
  exact rejectRay g 3 4 75 1 true 0 1 (13,1716,0) (13,3433,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut090 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^55) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,13)) := singleton 55 rfl hu
  subst u
  exact rejectRay g 3 4 75 1 true 0 1 (13,1717,0) (13,3435,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut091 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^36) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,9)) := singleton 36 rfl hu
  subst u
  exact rejectRay g 3 4 76 1 true 0 1 (12,858,0) (12,1717,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut092 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^40) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,10)) := singleton 40 rfl hu
  subst u
  exact rejectRay g 3 4 76 1 true 0 1 (13,858,0) (13,1717,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut093 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^32) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,8)) := singleton 32 rfl hu
  subst u
  exact rejectRay g 3 4 77 1 true 0 1 (13,1716,0) (13,3433,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut094 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^28) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,7)) := singleton 28 rfl hu
  subst u
  exact rejectRay g 3 4 78 1 true 0 1 (13,3432,0) (13,6865,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut095 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^24) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,6)) := singleton 24 rfl hu
  subst u
  exact rejectRay g 3 4 79 1 true 0 1 (12,1714,0) (12,3429,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut096 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^60) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,15)) := singleton 60 rfl hu
  subst u
  exact rejectRay g 3 4 79 1 true 0 1 (13,1716,0) (13,3433,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut097 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^56) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,14)) := singleton 56 rfl hu
  subst u
  exact rejectRay g 3 4 80 1 true 0 1 (13,3436,0) (13,6873,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut098 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^59) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,14)) := singleton 59 rfl hu
  subst u
  exact rejectRay g 3 4 80 1 true 0 1 (13,13740,0) (13,27481,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut099 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^22) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,5)) := singleton 22 rfl hu
  subst u
  exact rejectRay g 3 4 81 1 true 0 1 (13,6868,0) (13,13737,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut100 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^20) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,5)) := singleton 20 rfl hu
  subst u
  exact rejectRay g 3 4 82 1 true 0 1 (12,854,0) (12,1709,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut101 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^23) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,5)) := singleton 23 rfl hu
  subst u
  exact rejectRay g 3 4 82 1 true 0 1 (12,3430,0) (12,6861,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut102 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^41) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,10)) := singleton 41 rfl hu
  subst u
  exact repeated g 6 4 88 84 (by decide) (by decide) (by decide) (10,14,503) (by rfl) (by rfl)

theorem cut103 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^8) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,2)) := singleton 8 rfl hu
  subst u
  exact rejectDead g 6 4 91 (by decide) (by decide) (by rfl)

theorem cut104 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^10) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,2)) := singleton 10 rfl hu
  subst u
  exact rejectDead g 6 4 91 (by decide) (by decide) (by rfl)

theorem cut105 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^11) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,2)) := singleton 11 rfl hu
  subst u
  exact rejectDead g 6 4 91 (by decide) (by decide) (by rfl)

theorem cut106 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^0) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,0)) := singleton 0 rfl hu
  subst u
  exact diverge g 2 3 48 2 4 50 11 (0,173,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut107 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^57) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,14)) := singleton 57 rfl hu
  subst u
  exact repeated g 6 4 98 0 (by decide) (by decide) (by decide) (11,0,8063) (by rfl) (by rfl)

theorem cut108 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^37) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,9)) := singleton 37 rfl hu
  subst u
  exact diverge g 2 5 100 2 4 50 11 (9,173,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut109 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^17) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,4)) := singleton 17 rfl hu
  subst u
  exact diverge g 2 5 102 2 4 50 11 (4,173,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut110 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^15) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,3)) := singleton 15 rfl hu
  subst u
  exact diverge g 2 5 106 2 4 50 11 (3,693,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut111 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^21) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,5)) := singleton 21 rfl hu
  subst u
  exact diverge g 2 5 108 2 4 50 11 (5,173,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut112 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^13) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,3)) := singleton 13 rfl hu
  subst u
  exact diverge g 7 2 137 6 2 88 11 (3,14,119) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut113 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^47) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,true,11)) := singleton 47 rfl hu
  subst u
  exact rejectDead g 4 7 190 (by decide) (by decide) (by rfl)

theorem cut114 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^12) := by
  intro hu hv hw
  have ew : w = (some (false,false,3)) := singleton 12 rfl hw
  subst w
  exact diverge g 2 3 102 2 2 89 11 (3,125,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut115 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^46) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,true,11)) := singleton 46 rfl hu
  subst u
  exact rejectDead g 3 8 210 (by decide) (by decide) (by rfl)

theorem cut116 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^12) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,3)) := singleton 12 rfl hu
  subst u
  exact rejectDead g 3 8 250 (by decide) (by decide) (by rfl)

theorem cut117 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^49) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,12)) := singleton 49 rfl hu
  subst u
  exact rejectDelay g 4 3 516 3 4 207 0 (3,4083,0) (by rfl) (by rfl) (by decide) (by decide) (Or.inr (fun eq => (by decide : ((5,111,16) : Packed) ≠ word 3 4) (Option.some.inj eq)))

theorem cut118 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^53) allChoices allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,13)) := singleton 53 rfl hu
  subst u
  exact diverge g 4 3 220 4 4 321 11 (3,125,15) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut119 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^21) := by
  intro hu hv hw
  have ew : w = (some (true,false,5)) := singleton 21 rfl hw
  subst w
  exact diverge g 2 11 900 2 3 316 17 (5,11261,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut120 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^15) := by
  intro hu hv hw
  have ew : w = (some (true,true,3)) := singleton 15 rfl hw
  subst w
  exact diverge g 2 11 898 2 3 322 17 (3,45045,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut121 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^41) := by
  intro hu hv hw
  have ew : w = (some (true,false,10)) := singleton 41 rfl hw
  subst w
  exact diverge g 2 11 898 2 3 330 17 (3,45045,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut122 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^17) := by
  intro hu hv hw
  have ew : w = (some (true,false,4)) := singleton 17 rfl hw
  subst w
  exact diverge g 2 11 894 2 3 334 17 (4,11261,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut123 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices allChoices (2^37) := by
  intro hu hv hw
  have ew : w = (some (true,false,9)) := singleton 37 rfl hw
  subst w
  exact diverge g 2 11 892 2 3 340 17 (9,11261,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut124 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^66) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact repeated g 2 2 26 24 (by decide) (by decide) (by decide) (11,170,0) (by rfl) (by rfl)

theorem cut125 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^46) (2^8) := by
  intro hu hv hw
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact repeated g 2 2 26 24 (by decide) (by decide) (by decide) (11,170,0) (by rfl) (by rfl)

theorem cut126 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^69) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact repeated g 2 2 28 24 (by decide) (by decide) (by decide) (11,170,0) (by rfl) (by rfl)

theorem cut127 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^64) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (false,false,16)) := singleton 64 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut128 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^67) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,true,16)) := singleton 67 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut129 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^45) (2^11) := by
  intro hu hv hw
  have ev : v = (some (true,false,11)) := singleton 45 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut130 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^45) (2^1) := by
  intro hu hv hw
  have ev : v = (some (true,false,11)) := singleton 45 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 34 (by decide) (by decide) (by rfl)

theorem cut131 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^2) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  exact repeated g 4 3 41 37 (by decide) (by decide) (by decide) (16,26,30) (by rfl) (by rfl)

theorem cut132 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 4 3 42 (by decide) (by decide) (by rfl)

theorem cut133 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^8) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 4 3 42 (by decide) (by decide) (by rfl)

theorem cut134 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^70) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  exact rejectRay g 4 3 46 1 true 0 1 (13,3452,0) (13,6905,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut135 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^71) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,true,17)) := singleton 71 rfl hv
  subst v
  exact rejectRay g 4 3 46 1 true 0 1 (13,3580,0) (13,7161,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut136 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^46) (2^44) := by
  intro hu hv hw
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact repeated g 2 2 47 46 (by decide) (by decide) (by decide) (11,0,0) (by rfl) (by rfl)

theorem cut137 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^57) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (true,false,14)) := singleton 57 rfl hw
  subst w
  exact repeated g 4 2 48 0 (by decide) (by decide) (by decide) (11,0,479) (by rfl) (by rfl)

theorem cut138 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^69) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectRay g 4 3 48 1 true 0 1 (13,3580,0) (13,7161,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut139 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^69) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  exact rejectRay g 4 3 48 1 true 0 1 (13,3580,0) (13,7161,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut140 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^13) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 4 2 50 (by decide) (by decide) (by rfl)

theorem cut141 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^57) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (true,false,14)) := singleton 57 rfl hw
  subst w
  exact rejectDead g 2 2 50 (by decide) (by decide) (by rfl)

theorem cut142 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^64) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (false,false,16)) := singleton 64 rfl hw
  subst w
  exact rejectRay g 4 3 48 3 true 0 1 (16,832,0) (16,1664,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut143 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^65) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (true,false,16)) := singleton 65 rfl hw
  subst w
  exact rejectRay g 4 3 46 5 true 0 3 (16,208,2) (16,1664,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut144 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^66) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectRay g 4 3 48 3 true 0 3 (16,832,0) (16,6656,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut145 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^67) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (true,true,16)) := singleton 67 rfl hw
  subst w
  exact rejectRay g 4 3 48 3 true 0 3 (16,832,0) (16,6657,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut146 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^64) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (false,false,16)) := singleton 64 rfl hw
  subst w
  exact rejectRay g 4 3 48 3 true 0 1 (16,862,0) (16,1725,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut147 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^65) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (true,false,16)) := singleton 65 rfl hw
  subst w
  exact rejectRay g 4 3 46 5 true 0 3 (16,215,2) (16,1725,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut148 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^66) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectRay g 4 3 48 3 true 0 3 (16,862,0) (16,6900,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut149 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^67) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (true,true,16)) := singleton 67 rfl hw
  subst w
  exact rejectRay g 4 3 48 3 true 0 3 (16,862,0) (16,6901,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut150 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^65) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,false,16)) := singleton 65 rfl hw
  subst w
  exact rejectRay g 3 2 37 14 true 1 3 (11,26,7) (11,106,7) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut151 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^46) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 49 2 true 0 2 (11,346,0) (11,1386,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut152 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^2) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 3 (0,173,0) (0,1386,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut153 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^2) (2^8) := by
  intro hu hv hw
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut154 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^46) (2^10) := by
  intro hu hv hw
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 49 2 true 0 2 (11,346,0) (11,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut155 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^2) (2^10) := by
  intro hu hv hw
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut156 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^45) (2^9) := by
  intro hu hv hw
  have ev : v = (some (true,false,11)) := singleton 45 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 37 14 true 1 3 (11,26,7) (11,106,7) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

end LC18PivotSeal

import LC18PivotSealBase

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem cut540 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^28) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,7)) := singleton 28 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2768,0) (13,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut541 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^29) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,7)) := singleton 29 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut542 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^30) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,7)) := singleton 30 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,11072,0) (13,22145,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut543 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^31) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,7)) := singleton 31 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,11080,0) (13,22161,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut544 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^32) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,8)) := singleton 32 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,1384,0) (13,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut545 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^33) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,8)) := singleton 33 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 46 5 true 0 3 (8,43,2) (8,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut546 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^34) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,8)) := singleton 34 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,5536,0) (13,11073,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut547 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^35) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,8)) := singleton 35 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut548 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^36) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,9)) := singleton 36 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (12,692,0) (12,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut549 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^37) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,9)) := singleton 37 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 29 31 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut550 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^38) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,9)) := singleton 38 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (12,2768,0) (12,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut551 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^39) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,9)) := singleton 39 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (12,2770,0) (12,5541,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut552 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^40) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,10)) := singleton 40 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut553 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^41) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,10)) := singleton 41 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 24 27 true 3 6 (10,42,2) (10,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut554 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^42) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,10)) := singleton 42 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,2768,0) (13,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut555 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^43) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,10)) := singleton 43 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,2770,0) (13,5541,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut556 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^44) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,11)) := singleton 44 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact repeated g 2 2 26 24 (by decide) (by decide) (by decide) (11,170,0) (by rfl) (by rfl)

theorem cut557 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^45) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,11)) := singleton 45 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut558 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^47) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,11)) := singleton 47 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 49 2 true 0 2 (11,346,0) (11,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut559 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^48) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,12)) := singleton 48 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,346,0) (12,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut560 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^49) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,12)) := singleton 49 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 4 3 47 14 true 0 4 (0,416,1) (0,6661,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut561 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^50) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,12)) := singleton 50 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,1384,0) (12,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut562 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^51) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,12)) := singleton 51 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,1385,0) (12,2771,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut563 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^52) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,13)) := singleton 52 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,346,0) (13,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut564 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^53) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,13)) := singleton 53 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 20 272 true 1 11 (6,10,8) (6,11258,8) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut565 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^54) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,13)) := singleton 54 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,1384,0) (13,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut566 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^55) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,13)) := singleton 55 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,1385,0) (13,2771,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut567 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^56) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut568 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^57) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 48 (by decide) (by decide) (by rfl)

theorem cut569 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^57) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 50 (by decide) (by decide) (by rfl)

theorem cut570 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^57) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 49 (by decide) (by decide) (by rfl)

theorem cut571 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^60) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,15)) := singleton 60 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut572 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^65) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 4 3 46 6 true 0 4 (16,208,2) (16,3328,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut573 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^65) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 50 7 true 2 3 (2,692,0) (2,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut574 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^65) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 50 5 true 2 3 (2,692,0) (2,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut575 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^66) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 4 3 48 4 true 0 4 (16,832,0) (16,13312,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut576 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^66) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut577 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^66) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut578 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^67) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 4 3 48 4 true 0 4 (16,832,0) (16,13313,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut579 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^67) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 4 (0,173,0) (0,2770,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut580 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^69) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 4 3 47 6 true 0 4 (0,416,1) (0,6656,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut581 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^69) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 8 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut582 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^69) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 7 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut583 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^71) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,17)) := singleton 71 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 4 (0,173,0) (0,2770,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut584 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^72) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = none := singleton 72 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut585 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^0) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 47 5 true 0 3 (0,416,1) (0,3328,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut586 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^0) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 7 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut587 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^0) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut588 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^1) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 44 8 true 0 4 (0,208,3) (0,3328,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut589 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) (2^1) (2^11) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 44 8 true 0 4 (0,215,3) (0,3450,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut590 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^1) (2^11) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact diverge g 4 3 46 2 2 48 11 (2,0,1023) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut591 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^1) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 57 3 true 0 1 (0,346,2) (0,692,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut592 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^1) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 55 3 true 0 1 (0,346,2) (0,692,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut593 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^4) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,1)) := singleton 4 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 36 (by decide) (by decide) (by rfl)

theorem cut594 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^5) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,1)) := singleton 5 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 36 (by decide) (by decide) (by rfl)

theorem cut595 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^6) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,1)) := singleton 6 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut596 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^7) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,1)) := singleton 7 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut597 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^8) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,2)) := singleton 8 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut598 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^9) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,2)) := singleton 9 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 29 27 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut599 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^10) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,2)) := singleton 10 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (2,693,0) (2,1386,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut600 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^11) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,2)) := singleton 11 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (2,693,0) (2,1387,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut601 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^13) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,3)) := singleton 13 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 20 272 true 1 11 (6,10,8) (6,11258,8) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut602 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^14) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,3)) := singleton 14 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut603 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^15) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,3)) := singleton 15 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 20 266 true 1 11 (6,10,8) (6,11258,8) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut604 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^17) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,4)) := singleton 17 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 47 12 true 0 4 (0,416,1) (0,6661,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut605 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^18) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,4)) := singleton 18 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut606 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^19) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,4)) := singleton 19 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut607 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^20) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,5)) := singleton 20 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 59 1 true 0 1 (13,6660,0) (13,13321,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut608 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^21) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,5)) := singleton 21 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 20 260 true 1 11 (6,10,8) (6,11258,8) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut609 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^22) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,5)) := singleton 22 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (12,2770,0) (12,5541,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut610 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^23) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,5)) := singleton 23 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 60 1 true 0 1 (12,2766,0) (12,5533,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut611 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^24) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,6)) := singleton 24 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (12,1382,0) (12,2765,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut612 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^25) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,6)) := singleton 25 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (12,2766,0) (12,5533,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut613 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^26) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,6)) := singleton 26 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11092,0) (13,22185,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut614 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^27) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,6)) := singleton 27 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (12,5546,0) (12,11093,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut615 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^28) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,7)) := singleton 28 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1384,0) (12,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut616 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^29) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,7)) := singleton 29 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,2770,0) (12,5541,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut617 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^30) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,7)) := singleton 30 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,11088,0) (13,22177,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut618 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^31) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,7)) := singleton 31 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,11096,0) (13,22193,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut619 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^32) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,8)) := singleton 32 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut620 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^33) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,8)) := singleton 33 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut621 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^34) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,8)) := singleton 34 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,5544,0) (13,11089,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut622 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^35) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,8)) := singleton 35 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut623 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^36) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,9)) := singleton 36 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1386,0) (12,2773,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut624 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^37) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,9)) := singleton 37 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,2774,0) (12,5549,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut625 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^38) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,9)) := singleton 38 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (12,2772,0) (12,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut626 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^39) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,9)) := singleton 39 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (12,2774,0) (12,5549,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut627 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^40) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,10)) := singleton 40 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 47 4 true 0 2 (10,86,1) (10,346,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut628 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^41) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,10)) := singleton 41 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 47 6 true 0 4 (0,416,1) (0,6657,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut629 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^42) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,10)) := singleton 42 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut630 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^43) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,10)) := singleton 43 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,2774,0) (13,5549,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut631 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^44) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,11)) := singleton 44 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact repeated g 2 2 28 24 (by decide) (by decide) (by decide) (11,170,0) (by rfl) (by rfl)

theorem cut632 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^47) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,11)) := singleton 47 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 49 2 true 0 2 (11,346,0) (11,1387,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut633 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^49) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,12)) := singleton 49 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 20 284 true 1 11 (6,10,8) (6,11258,8) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut634 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^50) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,12)) := singleton 50 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,1386,0) (12,2773,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut635 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^51) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,12)) := singleton 51 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,1387,0) (12,2775,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut636 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^53) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,13)) := singleton 53 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 20 272 true 1 11 (6,10,8) (6,11258,8) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut637 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^54) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,13)) := singleton 54 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,1386,0) (13,2773,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut638 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^55) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,13)) := singleton 55 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,1387,0) (13,2775,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut639 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^56) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 54 (by decide) (by decide) (by rfl)

theorem cut640 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^56) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact repeated g 4 3 50 0 (by decide) (by decide) (by decide) (11,0,991) (by rfl) (by rfl)

theorem cut641 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^57) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 3 2 36 41 true 0 7 (0,13,14) (0,1704,14) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut642 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^57) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 3 2 36 45 true 0 7 (0,13,14) (0,1706,14) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut643 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^57) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 46 38 true 1 7 (8,43,2) (8,2773,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut644 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^61) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 44 (by decide) (by decide) (by rfl)

theorem cut645 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) (2^61) (2^11) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 47 10 true 0 4 (0,431,1) (0,6901,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut646 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^61) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 46 (by decide) (by decide) (by rfl)

theorem cut647 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^61) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 45 (by decide) (by decide) (by rfl)

theorem cut648 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^64) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 45 7 true 1 4 (16,416,1) (16,3328,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut649 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^64) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 46 10 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut650 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^65) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 42 10 true 1 5 (16,208,3) (16,3328,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut651 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^65) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 50 (by decide) (by decide) (by rfl)

theorem cut652 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^65) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 2 45 (by decide) (by decide) (by rfl)

theorem cut653 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^66) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 48 4 true 0 4 (16,832,0) (16,13314,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut654 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^66) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 4 (0,173,0) (0,2772,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut655 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^66) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1386,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut656 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^67) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 4 3 48 4 true 0 4 (16,832,0) (16,13315,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut657 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^67) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 4 (0,173,0) (0,2774,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut658 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^71) (2^11) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,17)) := singleton 71 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 4 (0,173,0) (0,2774,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut659 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^3) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (true,true,0)) := singleton 3 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 1 2 (0,173,0) (0,345,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut660 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^28) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (false,false,7)) := singleton 28 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,688,0) (13,1377,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut661 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^30) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (false,true,7)) := singleton 30 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 4 3 47 1 true 0 1 (12,1566,0) (12,3133,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut662 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^33) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (true,false,8)) := singleton 33 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 46 7 true 0 1 (8,43,2) (8,86,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut663 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^34) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (false,true,8)) := singleton 34 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 4 3 48 1 true 0 1 (13,3196,0) (13,6393,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut664 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^42) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (false,true,10)) := singleton 42 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,688,0) (13,1377,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut665 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^57) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 3 2 37 38 true 1 3 (11,26,7) (11,106,7) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut666 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^58) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (13,2756,0) (13,5513,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut667 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) (2^59) (2^44) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ev : v = (some (true,true,14)) := singleton 59 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (13,2764,0) (13,5529,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut668 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^1) (2^49) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact diverge g 2 3 84 2 4 196 11 (3,755,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut669 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^62) (2^49) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact diverge g 2 7 122 2 4 58 11 (12,693,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut670 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^68) (2^49) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact diverge g 2 7 122 2 4 56 11 (12,693,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut671 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^1) (2^53) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact diverge g 2 3 84 2 4 196 11 (3,755,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut672 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^62) (2^53) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact diverge g 2 7 170 2 4 106 11 (3,2803,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut673 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^68) (2^53) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact diverge g 2 7 170 2 4 104 11 (3,2803,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut674 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^2) (2^64) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (false,false,16)) := singleton 64 rfl hw
  subst w
  exact repeated g 2 2 49 47 (by decide) (by decide) (by decide) (11,0,0) (by rfl) (by rfl)

theorem cut675 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^2) (2^65) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,16)) := singleton 65 rfl hw
  subst w
  exact rejectRay g 4 3 51 2 false 0 2 (16,0,122) (16,0,490) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut676 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^1) (2^66) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectDead g 2 2 32 (by decide) (by decide) (by rfl)

theorem cut677 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^62) (2^66) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectRay g 2 3 48 12 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut678 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^68) (2^66) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectRay g 2 3 48 9 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut679 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^2) (2^67) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,true,16)) := singleton 67 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut680 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^1) (2^69) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectDead g 2 2 34 (by decide) (by decide) (by rfl)

theorem cut681 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^62) (2^69) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectRay g 2 3 48 14 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut682 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^68) (2^69) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectRay g 2 3 48 11 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

end LC18PivotSeal

import LC18PivotSealBase

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem cut366 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^1) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 55 3 true 0 1 (0,86,2) (0,172,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut367 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^3) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,0)) := singleton 3 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 1 (0,173,0) (0,347,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut368 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^4) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,1)) := singleton 4 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 34 (by decide) (by decide) (by rfl)

theorem cut369 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^5) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,1)) := singleton 5 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 34 (by decide) (by decide) (by rfl)

theorem cut370 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^6) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,1)) := singleton 6 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut371 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^7) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,1)) := singleton 7 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut372 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^8) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,2)) := singleton 8 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut373 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^10) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,2)) := singleton 10 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (2,173,0) (2,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut374 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^11) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,2)) := singleton 11 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (2,173,0) (2,347,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut375 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^12) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,3)) := singleton 12 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 4 2 51 (by decide) (by decide) (by rfl)

theorem cut376 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^13) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,3)) := singleton 13 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 4 2 51 (by decide) (by decide) (by rfl)

theorem cut377 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^14) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,3)) := singleton 14 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut378 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^15) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,3)) := singleton 15 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 5 153 2 2 111 11 (3,1403,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut379 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^16) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,4)) := singleton 16 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 4 2 50 (by decide) (by decide) (by rfl)

theorem cut380 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^17) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,4)) := singleton 17 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 5 579 2 2 509 11 (4,2046,3) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut381 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^18) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,4)) := singleton 18 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut382 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^19) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,4)) := singleton 19 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut383 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^20) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,5)) := singleton 20 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 58 1 true 0 1 (13,3332,0) (13,6665,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut384 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^21) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,5)) := singleton 21 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 5 153 2 2 107 11 (5,350,3) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut385 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^22) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,5)) := singleton 22 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (12,690,0) (12,1381,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut386 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^23) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,5)) := singleton 23 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 60 1 true 0 1 (13,13324,0) (13,26649,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut387 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^24) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,6)) := singleton 24 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 57 1 true 0 1 (13,6660,0) (13,13321,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut388 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^25) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,6)) := singleton 25 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 58 1 true 0 1 (13,13324,0) (13,26649,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut389 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^26) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,6)) := singleton 26 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut390 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^27) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,6)) := singleton 27 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (12,1386,0) (12,2773,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut391 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^28) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,7)) := singleton 28 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,344,0) (12,689,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut392 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^29) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,7)) := singleton 29 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,690,0) (12,1381,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut393 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^30) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,7)) := singleton 30 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2768,0) (13,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut394 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^31) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,7)) := singleton 31 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2776,0) (13,5553,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut395 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^32) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,8)) := singleton 32 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 54 1 true 0 1 (13,3328,0) (13,6657,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut396 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^33) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,8)) := singleton 33 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,1388,0) (13,2777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut397 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^34) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,8)) := singleton 34 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,1384,0) (13,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut398 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^35) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,8)) := singleton 35 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,1388,0) (13,2777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut399 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^36) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,9)) := singleton 36 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 53 1 true 0 1 (12,1664,0) (12,3329,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut400 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^37) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,9)) := singleton 37 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,694,0) (12,1389,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut401 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^38) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,9)) := singleton 38 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (12,692,0) (12,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut402 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^39) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,9)) := singleton 39 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (12,694,0) (12,1389,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut403 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^40) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,10)) := singleton 40 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact repeated g 2 2 26 22 (by decide) (by decide) (by decide) (10,42,1) (by rfl) (by rfl)

theorem cut404 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^41) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,10)) := singleton 41 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 24 33 true 3 6 (10,42,2) (10,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut405 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^42) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,10)) := singleton 42 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut406 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^43) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,10)) := singleton 43 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (13,694,0) (13,1389,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut407 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^44) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,11)) := singleton 44 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact repeated g 2 2 41 39 (by decide) (by decide) (by decide) (2,0,0) (by rfl) (by rfl)

theorem cut408 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^45) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,11)) := singleton 45 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut409 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^47) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,11)) := singleton 47 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut410 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^48) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,12)) := singleton 48 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 52 1 true 0 1 (12,832,0) (12,1665,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut411 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^49) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,12)) := singleton 49 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 11 1095 2 3 691 17 (12,22526,3) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut412 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^50) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,12)) := singleton 50 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,346,0) (12,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut413 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^51) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,12)) := singleton 51 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (12,347,0) (12,695,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut414 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^52) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,13)) := singleton 52 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 52 1 true 0 1 (13,832,0) (13,1665,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut415 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^53) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,13)) := singleton 53 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 9 1037 2 2 1195 11 (3,360445,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut416 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^54) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,13)) := singleton 54 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,346,0) (13,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut417 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^55) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,13)) := singleton 55 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 51 1 true 0 1 (13,347,0) (13,695,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut418 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^56) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 57 1 true 0 1 (13,6660,0) (13,13321,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut419 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^57) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 56 (by decide) (by decide) (by rfl)

theorem cut420 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^57) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 3 2 63 14 true 2 4 (15,106,3) (15,426,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut421 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^57) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 3 2 46 38 true 3 5 (8,53,2) (8,213,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut422 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^60) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,15)) := singleton 60 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact repeated g 2 2 29 21 (by decide) (by decide) (by decide) (8,21,2) (by rfl) (by rfl)

theorem cut423 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^63) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,1388,0) (13,2777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut424 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^64) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact repeated g 2 2 33 29 (by decide) (by decide) (by decide) (16,84,0) (by rfl) (by rfl)

theorem cut425 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^64) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact repeated g 2 2 31 21 (by decide) (by decide) (by decide) (8,21,2) (by rfl) (by rfl)

theorem cut426 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^65) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 46 6 true 0 2 (16,208,2) (16,832,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut427 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^65) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 64 7 true 2 3 (2,692,0) (2,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut428 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^65) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 46 18 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut429 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^67) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 48 4 true 0 2 (16,832,0) (16,3329,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut430 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^71) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,17)) := singleton 71 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 2 (0,173,0) (0,694,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut431 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^72) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = none := singleton 72 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut432 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^0) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 280 3 false 1 2 (0,0,0) (0,0,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut433 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^0) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 4 65 (by decide) (by decide) (by rfl)

theorem cut434 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^1) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 42 (by decide) (by decide) (by rfl)

theorem cut435 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) (2^1) (2^9) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 41 11 true 0 3 (0,107,7) (0,862,7) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut436 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^1) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 37 (by decide) (by decide) (by rfl)

theorem cut437 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^1) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 35 (by decide) (by decide) (by rfl)

theorem cut438 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^2) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 47 5 true 0 3 (0,416,1) (0,3328,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut439 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) (2^2) (2^9) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 47 5 true 0 3 (0,431,1) (0,3450,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut440 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^2) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact repeated g 2 2 28 24 (by decide) (by decide) (by decide) (11,170,0) (by rfl) (by rfl)

theorem cut441 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^2) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 48 7 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut442 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^2) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut443 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^3) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,0)) := singleton 3 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 47 5 true 0 3 (0,416,1) (0,3329,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut444 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^4) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,1)) := singleton 4 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 34 (by decide) (by decide) (by rfl)

theorem cut445 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^5) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,1)) := singleton 5 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 34 (by decide) (by decide) (by rfl)

theorem cut446 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^6) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,1)) := singleton 6 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact repeated g 2 2 27 25 (by decide) (by decide) (by decide) (2,85,2) (by rfl) (by rfl)

theorem cut447 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^8) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,2)) := singleton 8 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut448 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^9) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,2)) := singleton 9 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 7 69 2 2 59 11 (3,1383,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut449 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^10) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,2)) := singleton 10 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut450 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^11) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,2)) := singleton 11 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut451 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^12) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,3)) := singleton 12 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 4 2 51 (by decide) (by decide) (by rfl)

theorem cut452 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^13) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,3)) := singleton 13 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 4 2 51 (by decide) (by decide) (by rfl)

theorem cut453 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^15) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,3)) := singleton 15 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 4 54 25 true 6 9 (3,851,0) (3,6867,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut454 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^16) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,4)) := singleton 16 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 4 2 50 (by decide) (by decide) (by rfl)

theorem cut455 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^17) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,4)) := singleton 17 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 4 54 29 true 6 9 (3,851,0) (3,6867,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut456 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^19) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,4)) := singleton 19 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 4 55 23 true 5 8 (4,425,1) (4,3433,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut457 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^20) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,5)) := singleton 20 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 4 57 21 true 3 6 (5,106,4) (5,858,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut458 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^21) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,5)) := singleton 21 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 44 112 true 0 8 (0,208,3) (0,53373,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut459 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^22) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,5)) := singleton 22 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 59 1 true 0 1 (13,6660,0) (13,13321,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut460 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^23) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,5)) := singleton 23 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 60 1 true 0 1 (13,3332,0) (13,6665,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut461 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^25) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,6)) := singleton 25 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 59 1 true 0 1 (13,26652,0) (13,53305,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut462 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^26) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,6)) := singleton 26 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (12,1382,0) (12,2765,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut463 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^27) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,6)) := singleton 27 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 61 1 true 0 1 (13,26652,0) (13,53305,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut464 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^28) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,7)) := singleton 28 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 38 18 true 2 4 (2,52,3) (2,212,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut465 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^29) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,7)) := singleton 29 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (12,1382,0) (12,2765,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut466 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^30) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,7)) := singleton 30 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1384,0) (12,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut467 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^31) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,7)) := singleton 31 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1388,0) (12,2777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut468 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^32) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,8)) := singleton 32 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 45 6 true 0 2 (8,21,5) (8,86,5) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut469 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^34) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,8)) := singleton 34 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut470 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^35) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,8)) := singleton 35 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2780,0) (13,5561,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut471 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^37) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,9)) := singleton 37 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (12,1390,0) (12,2781,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut472 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^38) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,9)) := singleton 38 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1386,0) (12,2773,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut473 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^39) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,9)) := singleton 39 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1390,0) (12,2781,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut474 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^40) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,10)) := singleton 40 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut475 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^41) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,10)) := singleton 41 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 18 47 true 3 8 (5,40,3) (5,1384,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut476 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^42) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,10)) := singleton 42 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 47 4 true 0 2 (10,86,1) (10,346,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut477 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^43) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,10)) := singleton 43 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 47 4 true 0 2 (10,86,1) (10,347,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut478 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^44) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,11)) := singleton 44 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 86 2 false 0 2 (2,0,682) (2,0,2730) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut479 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^47) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,11)) := singleton 47 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 44 46 true 0 4 (8,10,11) (8,173,11) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut480 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^48) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,12)) := singleton 48 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 85 1 true 0 1 (12,442,0) (12,885,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut481 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^49) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,12)) := singleton 49 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 7 170 2 4 102 11 (3,2803,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut482 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^51) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,12)) := singleton 51 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 44 118 true 0 8 (0,208,3) (0,53373,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut483 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^53) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,13)) := singleton 53 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 5 154 2 2 160 11 (3,701,3) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut484 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^55) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,13)) := singleton 55 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 4 53 25 true 5 8 (13,425,1) (13,3433,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut485 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^56) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 87 1 true 0 1 (13,106580,0) (13,213161,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut486 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) (2^56) (2^9) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 48 19 true 5 8 (0,213,0) (0,1717,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut487 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^56) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 78 1 true 0 1 (13,3412,0) (13,6825,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut488 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^56) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 76 1 true 0 1 (13,3412,0) (13,6825,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut489 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^56) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 2 74 1 true 0 1 (13,3412,0) (13,6825,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut490 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^57) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 4 36 84 true 0 8 (0,13,62) (0,3434,62) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut491 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^58) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 54 (by decide) (by decide) (by rfl)

theorem cut492 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^58) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 20 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut493 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^58) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 18 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut494 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^59) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,14)) := singleton 59 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 3 4 36 90 true 0 8 (0,13,62) (0,3434,62) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut495 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^61) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 46 (by decide) (by decide) (by rfl)

theorem cut496 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) (2^61) (2^9) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 44 13 true 0 3 (0,215,3) (0,1725,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut497 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^61) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 16 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut498 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^61) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 14 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut499 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^63) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectDead g 2 2 50 (by decide) (by decide) (by rfl)

theorem cut500 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^63) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 18 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut501 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^63) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 16 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut502 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^64) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 48 8 true 0 2 (16,832,0) (16,3328,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut503 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^64) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 58 12 true 0 2 (0,173,2) (0,692,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut504 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^65) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 43 9 true 0 3 (16,104,6) (16,832,6) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut505 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^65) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 18 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut506 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^65) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 14 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut507 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^66) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 45 7 true 1 4 (16,416,1) (16,3328,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut508 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^66) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 10 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut509 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^66) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 8 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut510 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^67) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 4 3 42 11 true 1 4 (16,208,3) (16,1664,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut511 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^67) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 20 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut512 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^67) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 16 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut513 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^71) (2^9) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,17)) := singleton 71 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2780,0) (13,5561,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut514 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^72) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = none := singleton 72 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut515 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^0) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut516 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^3) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,0)) := singleton 3 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 3 (0,173,0) (0,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut517 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^4) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,1)) := singleton 4 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut518 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^5) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,1)) := singleton 5 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut519 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^6) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,1)) := singleton 6 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut520 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^7) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,1)) := singleton 7 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 26 (by decide) (by decide) (by rfl)

theorem cut521 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^8) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,2)) := singleton 8 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 31 (by decide) (by decide) (by rfl)

theorem cut522 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^10) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,2)) := singleton 10 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (2,692,0) (2,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut523 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^11) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,2)) := singleton 11 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 50 1 true 0 1 (2,692,0) (2,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut524 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^12) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,3)) := singleton 12 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut525 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^13) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,3)) := singleton 13 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut526 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^14) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,3)) := singleton 14 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut527 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^15) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,3)) := singleton 15 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 29 25 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut528 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^16) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,4)) := singleton 16 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut529 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^17) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,4)) := singleton 17 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 29 29 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut530 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^18) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,4)) := singleton 18 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut531 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^19) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,4)) := singleton 19 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut532 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^20) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,5)) := singleton 20 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (12,690,0) (12,1381,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut533 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^21) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,5)) := singleton 21 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 29 23 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut534 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^22) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,5)) := singleton 22 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut535 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^23) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,5)) := singleton 23 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 59 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut536 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^24) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,6)) := singleton 24 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut537 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^25) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,6)) := singleton 25 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut538 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^26) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,6)) := singleton 26 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11076,0) (13,22153,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut539 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^27) (2^10) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,6)) := singleton 27 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (12,5538,0) (12,11077,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

end LC18PivotSeal

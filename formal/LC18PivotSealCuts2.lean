import LC18PivotSealBase

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem cut281 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^12) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,false,3)) := singleton 12 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact diverge g 2 11 897 2 3 329 17 (3,22522,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut282 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^14) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,true,3)) := singleton 14 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 11 897 2 3 329 17 (3,22522,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut283 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^52) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,false,13)) := singleton 52 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact diverge g 2 11 898 2 3 330 17 (3,45045,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut284 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^54) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,true,13)) := singleton 54 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 11 898 2 3 330 17 (3,45045,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut285 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^7) (2^9) := by
  intro hu hv hw
  have ev : v = (some (true,true,1)) := singleton 7 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 11 895 2 3 335 17 (1,22523,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut286 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^48) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,false,12)) := singleton 48 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact diverge g 2 11 893 2 3 341 17 (12,22522,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut287 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^50) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,true,12)) := singleton 50 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 11 893 2 3 341 17 (12,22522,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut288 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^36) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,false,9)) := singleton 36 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 11 891 2 3 347 17 (9,5630,5) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut289 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^53) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact rejectDelay g 4 3 1182 3 4 1226 0 (3,917495,0) (by rfl) (by rfl) (by decide) (by decide) (Or.inl (by decide))

theorem cut290 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^72) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = none := singleton 72 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 27 (by decide) (by decide) (by rfl)

theorem cut291 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^3) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,0)) := singleton 3 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut292 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^4) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,1)) := singleton 4 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut293 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^5) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,1)) := singleton 5 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut294 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^6) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,1)) := singleton 6 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut295 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^7) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,1)) := singleton 7 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 28 (by decide) (by decide) (by rfl)

theorem cut296 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^8) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,2)) := singleton 8 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 33 (by decide) (by decide) (by rfl)

theorem cut297 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^10) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,2)) := singleton 10 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (2,692,0) (2,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut298 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^11) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,2)) := singleton 11 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 52 1 true 0 1 (2,692,0) (2,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut299 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^12) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,3)) := singleton 12 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut300 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^13) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,3)) := singleton 13 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut301 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^14) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,3)) := singleton 14 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 30 (by decide) (by decide) (by rfl)

theorem cut302 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^15) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,3)) := singleton 15 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 29 27 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut303 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^16) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,4)) := singleton 16 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut304 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^17) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,4)) := singleton 17 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 29 31 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut305 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^18) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,4)) := singleton 18 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut306 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^19) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,4)) := singleton 19 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 29 (by decide) (by decide) (by rfl)

theorem cut307 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^20) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,5)) := singleton 20 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (12,690,0) (12,1381,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut308 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^21) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,5)) := singleton 21 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 29 25 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut309 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^22) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,5)) := singleton 22 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 59 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut310 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^23) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,5)) := singleton 23 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 61 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut311 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^24) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,6)) := singleton 24 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut312 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^25) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,6)) := singleton 25 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 59 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut313 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^26) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,6)) := singleton 26 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (13,11076,0) (13,22153,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut314 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^27) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,6)) := singleton 27 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (12,5538,0) (12,11077,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut315 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^28) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,7)) := singleton 28 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2768,0) (13,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut316 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^29) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,7)) := singleton 29 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut317 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^30) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,7)) := singleton 30 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11072,0) (13,22145,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut318 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^31) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,7)) := singleton 31 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11080,0) (13,22161,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut319 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^32) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,8)) := singleton 32 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,1384,0) (13,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut320 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^33) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,8)) := singleton 33 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 46 7 true 0 3 (8,43,2) (8,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut321 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^34) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,8)) := singleton 34 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5536,0) (13,11073,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut322 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^35) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,8)) := singleton 35 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut323 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^36) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,9)) := singleton 36 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,692,0) (12,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut324 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^37) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,9)) := singleton 37 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 29 33 true 2 5 (6,21,4) (6,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut325 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^38) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,9)) := singleton 38 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,2768,0) (12,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut326 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^39) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,9)) := singleton 39 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (12,2770,0) (12,5541,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut327 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^40) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,10)) := singleton 40 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut328 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^41) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,10)) := singleton 41 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 24 29 true 3 6 (10,42,2) (10,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut329 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^42) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,10)) := singleton 42 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2768,0) (13,5537,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut330 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^43) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,10)) := singleton 43 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2770,0) (13,5541,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut331 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^44) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,11)) := singleton 44 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact repeated g 2 2 28 24 (by decide) (by decide) (by decide) (11,170,0) (by rfl) (by rfl)

theorem cut332 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^47) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,11)) := singleton 47 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 4 3 44 11 true 0 5 (0,208,3) (0,6656,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut333 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^47) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,true,11)) := singleton 47 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 50 10 true 0 2 (0,173,2) (0,692,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut334 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^47) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,true,11)) := singleton 47 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 50 8 true 0 2 (0,173,2) (0,692,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut335 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^48) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,12)) := singleton 48 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,346,0) (12,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut336 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^49) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,12)) := singleton 49 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 4 3 47 16 true 0 4 (0,416,1) (0,6661,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut337 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^50) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,12)) := singleton 50 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1384,0) (12,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut338 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^51) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,12)) := singleton 51 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (12,1385,0) (12,2771,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut339 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^52) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,13)) := singleton 52 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,346,0) (13,693,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut340 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^53) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,13)) := singleton 53 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 20 278 true 1 11 (6,10,8) (6,11258,8) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut341 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^54) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,13)) := singleton 54 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,1384,0) (13,2769,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut342 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^55) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,13)) := singleton 55 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 53 1 true 0 1 (13,1385,0) (13,2771,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut343 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^56) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut344 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^57) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 52 (by decide) (by decide) (by rfl)

theorem cut345 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^57) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 54 (by decide) (by decide) (by rfl)

theorem cut346 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^57) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectDead g 2 2 53 (by decide) (by decide) (by rfl)

theorem cut347 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^65) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 4 3 46 8 true 0 4 (16,208,2) (16,3328,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut348 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^65) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 50 7 true 0 1 (0,173,2) (0,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut349 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^65) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,16)) := singleton 65 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 50 5 true 0 1 (0,173,2) (0,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut350 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^66) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 4 3 48 6 true 0 4 (16,832,0) (16,13312,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut351 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^66) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 8 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut352 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^66) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 7 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut353 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^67) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 4 3 48 6 true 0 4 (16,832,0) (16,13313,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut354 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^67) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 8 true 0 4 (0,173,0) (0,2770,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut355 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^67) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,true,16)) := singleton 67 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut356 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^69) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 4 3 47 8 true 0 4 (0,416,1) (0,6656,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut357 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^69) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 10 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut358 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) (2^69) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 9 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut359 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^71) (2^1) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,true,17)) := singleton 71 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 4 (0,173,0) (0,2770,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut360 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^72) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = none := singleton 72 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectDead g 2 2 25 (by decide) (by decide) (by rfl)

theorem cut361 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^0) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact repeated g 4 2 97 94 (by decide) (by decide) (by decide) (0,0,0) (by rfl) (by rfl)

theorem cut362 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) (2^1) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 51 3 true 1 2 (2,1664,0) (2,3328,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut363 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) (2^1) (2^8) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 4 3 44 8 true 0 2 (0,215,3) (0,862,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut364 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^1) (2^8) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 3 2 57 4 2 37 11 (16,26,14) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut365 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) (2^1) (2^8) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 57 3 true 0 1 (0,86,2) (0,172,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

end LC18PivotSeal

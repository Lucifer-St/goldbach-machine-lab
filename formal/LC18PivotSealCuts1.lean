import LC18PivotSealBase

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem cut157 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^3) (2^11) := by
  intro hu hv hw
  have ev : v = (some (true,true,0)) := singleton 3 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 3 true 0 3 (0,173,0) (0,1387,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut158 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^69) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectRay g 4 3 47 5 true 0 3 (0,416,1) (0,3328,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut159 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^69) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectRay g 4 3 47 5 true 0 3 (0,431,1) (0,3450,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut160 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^65) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (true,false,16)) := singleton 65 rfl hw
  subst w
  exact rejectRay g 2 3 46 6 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut161 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^66) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut162 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^70) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 4 (0,173,0) (0,2772,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut163 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^70) (2^8) := by
  intro hu hv hw
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut164 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^68) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 6 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut165 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^70) (2^10) := by
  intro hu hv hw
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut166 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^68) (2^10) := by
  intro hu hv hw
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 4 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut167 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) allChoices (2^67) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ew : w = (some (true,true,16)) := singleton 67 rfl hw
  subst w
  exact rejectRay g 2 3 26 27 true 5 8 (3,169,0) (3,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut168 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^64) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (false,false,16)) := singleton 64 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut169 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^66) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut170 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^67) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (true,true,16)) := singleton 67 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1386,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut171 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^64) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (false,false,16)) := singleton 64 rfl hw
  subst w
  exact repeated g 2 4 53 49 (by decide) (by decide) (by decide) (16,346,0) (by rfl) (by rfl)

theorem cut172 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^1) (2^10) := by
  intro hu hv hw
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 50 3 true 1 2 (2,692,0) (2,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut173 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^1) (2^1) := by
  intro hu hv hw
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 50 3 true 0 1 (0,173,2) (0,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut174 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^62) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1386,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut175 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^62) (2^8) := by
  intro hu hv hw
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut176 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^46) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 49 4 true 1 3 (11,346,0) (11,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut177 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^62) (2^10) := by
  intro hu hv hw
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut178 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^46) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 49 4 true 1 3 (11,346,0) (11,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut179 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^2) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut180 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^0) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,false,0)) := singleton 0 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 5 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut181 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) allChoices (2^64) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ew : w = (some (false,false,16)) := singleton 64 rfl hw
  subst w
  exact diverge g 2 3 26 2 2 28 11 (3,169,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut182 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^10) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectDead g 2 4 54 (by decide) (by decide) (by rfl)

theorem cut183 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^11) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectDead g 2 4 54 (by decide) (by decide) (by rfl)

theorem cut184 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^65) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (true,false,16)) := singleton 65 rfl hw
  subst w
  exact rejectRay g 2 3 46 8 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut185 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^69) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut186 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^1) (2^44) := by
  intro hu hv hw
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 51 3 true 0 1 (11,86,1) (11,172,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut187 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^9) (2^8) := by
  intro hu hv hw
  have ev : v = (some (true,false,2)) := singleton 9 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 3 26 2 2 28 11 (3,169,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut188 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^62) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 46 8 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut189 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^70) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 4 (0,173,0) (0,2768,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut190 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^68) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 6 true 0 2 (0,173,0) (0,692,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut191 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^2) (2^44) := by
  intro hu hv hw
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact repeated g 2 2 54 53 (by decide) (by decide) (by decide) (11,0,0) (by rfl) (by rfl)

theorem cut192 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^60) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,false,15)) := singleton 60 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 46 8 true 0 2 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut193 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^69) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (true,false,17)) := singleton 69 rfl hw
  subst w
  exact rejectRay g 2 3 48 7 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut194 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^13) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 2 4 55 (by decide) (by decide) (by rfl)

theorem cut195 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^67) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (true,true,16)) := singleton 67 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut196 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^68) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut197 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^70) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut198 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^68) (2^8) := by
  intro hu hv hw
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 54 1 true 0 1 (13,692,0) (13,1385,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut199 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^62) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 7 true 0 3 (0,173,0) (0,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut200 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^61) (2^10) := by
  intro hu hv hw
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 50 5 true 2 3 (2,692,0) (2,1384,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut201 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^61) (2^1) := by
  intro hu hv hw
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 50 5 true 0 1 (0,173,2) (0,346,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut202 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^60) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,false,15)) := singleton 60 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 48 7 true 0 1 (0,173,0) (0,346,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut203 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^68) (2^44) := by
  intro hu hv hw
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact repeated g 2 2 55 54 (by decide) (by decide) (by decide) (11,0,0) (by rfl) (by rfl)

theorem cut204 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^13) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 2 4 56 (by decide) (by decide) (by rfl)

theorem cut205 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^61) (2^44) := by
  intro hu hv hw
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact rejectRay g 2 3 51 5 true 1 2 (11,86,1) (11,172,1) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut206 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^69) (2^11) := by
  intro hu hv hw
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut207 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^69) (2^8) := by
  intro hu hv hw
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,1388,0) (13,2777,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut208 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^63) (2^11) := by
  intro hu hv hw
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5548,0) (13,11097,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut209 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^63) (2^10) := by
  intro hu hv hw
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 55 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut210 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^66) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (false,true,16)) := singleton 66 rfl hw
  subst w
  exact rejectRay g 2 3 12 45 true 1 4 (11,10,15) (11,86,15) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut211 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^46) (2^13) := by
  intro hu hv hw
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 2 2 57 (by decide) (by decide) (by rfl)

theorem cut212 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^58) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11092,0) (13,22185,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut213 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^69) (2^9) := by
  intro hu hv hw
  have ev : v = (some (true,false,17)) := singleton 69 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2780,0) (13,5561,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut214 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^59) (2^10) := by
  intro hu hv hw
  have ev : v = (some (true,true,14)) := singleton 59 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11084,0) (13,22169,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut215 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^59) (2^8) := by
  intro hu hv hw
  have ev : v = (some (true,true,14)) := singleton 59 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2780,0) (13,5561,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut216 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^58) (2^10) := by
  intro hu hv hw
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11076,0) (13,22153,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut217 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^58) (2^8) := by
  intro hu hv hw
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2772,0) (13,5545,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut218 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^59) (2^11) := by
  intro hu hv hw
  have ev : v = (some (true,true,14)) := singleton 59 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,11100,0) (13,22201,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut219 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^33) (2^9) := by
  intro hu hv hw
  have ev : v = (some (true,false,8)) := singleton 33 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 56 1 true 0 1 (13,2780,0) (13,5561,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut220 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^2) (2^13) := by
  intro hu hv hw
  have ev : v = (some (false,true,0)) := singleton 2 rfl hv
  subst v
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 2 2 58 (by decide) (by decide) (by rfl)

theorem cut221 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^63) (2^1) := by
  intro hu hv hw
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 57 1 true 0 1 (13,5540,0) (13,11081,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut222 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^57) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (true,false,14)) := singleton 57 rfl hw
  subst w
  exact rejectRay g 4 3 44 15 true 0 3 (0,215,3) (0,1725,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut223 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^70) (2^13) := by
  intro hu hv hw
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 2 2 59 (by decide) (by decide) (by rfl)

theorem cut224 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^68) (2^13) := by
  intro hu hv hw
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 2 2 59 (by decide) (by decide) (by rfl)

theorem cut225 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^59) (2^1) := by
  intro hu hv hw
  have ev : v = (some (true,true,14)) := singleton 59 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (13,11084,0) (13,22169,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut226 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^58) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact rejectRay g 2 3 58 1 true 0 1 (13,11076,0) (13,22153,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut227 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^62) (2^13) := by
  intro hu hv hw
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectDead g 2 2 60 (by decide) (by decide) (by rfl)

theorem cut228 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^57) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,false,14)) := singleton 57 rfl hw
  subst w
  exact rejectRay g 3 2 37 24 true 1 3 (11,26,7) (11,106,7) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut229 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^70) (2^44) := by
  intro hu hv hw
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact repeated g 2 2 61 60 (by decide) (by decide) (by decide) (11,0,0) (by rfl) (by rfl)

theorem cut230 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^57) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (true,false,14)) := singleton 57 rfl hw
  subst w
  exact rejectRay g 2 3 46 16 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut231 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^62) (2^44) := by
  intro hu hv hw
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact repeated g 2 2 62 61 (by decide) (by decide) (by decide) (11,0,0) (by rfl) (by rfl)

theorem cut232 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^57) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (true,false,14)) := singleton 57 rfl hw
  subst w
  exact rejectRay g 2 3 46 18 true 1 3 (8,43,2) (8,173,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut233 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^9) (2^10) := by
  intro hu hv hw
  have ev : v = (some (true,false,2)) := singleton 9 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact diverge g 2 5 32 2 2 32 11 (3,679,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut234 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^9) (2^1) := by
  intro hu hv hw
  have ev : v = (some (true,false,2)) := singleton 9 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact diverge g 2 5 32 2 2 34 11 (3,679,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut235 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^60) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,false,15)) := singleton 60 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 23 43 true 2 5 (8,21,4) (8,173,4) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut236 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^1) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact diverge g 2 5 12 2 4 58 11 (11,10,63) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut237 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^46) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  exact rejectDelay g 4 3 39 3 4 37 0 (11,26,31) (by rfl) (by rfl) (by decide) (by decide) (Or.inr (fun eq => (by decide : ((3,0,247) : Packed) ≠ word 3 4) (Option.some.inj eq)))

theorem cut238 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^53) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact rejectRay g 3 4 52 25 true 4 7 (13,212,2) (13,1716,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut239 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^53) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact rejectRay g 3 4 52 27 true 4 7 (13,212,2) (13,1716,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut240 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^1) (2^13) := by
  intro hu hv hw
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectRay g 3 2 76 3 true 0 1 (0,221,2) (0,442,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut241 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^61) (2^13) := by
  intro hu hv hw
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact rejectRay g 3 2 76 5 true 0 1 (0,221,2) (0,442,2) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut242 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^52) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,false,13)) := singleton 52 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact rejectRay g 2 3 85 1 true 0 1 (13,378,0) (13,757,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut243 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^61) (2^8) := by
  intro hu hv hw
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 3 54 2 4 46 11 (8,43,6) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut244 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^1) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (true,false,0)) := singleton 1 rfl hv
  subst v
  exact rejectDead g 6 4 95 (by decide) (by decide) (by rfl)

theorem cut245 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^57) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (true,false,14)) := singleton 57 rfl hv
  subst v
  exact repeated g 6 4 95 83 (by decide) (by decide) (by decide) (8,7,1006) (by rfl) (by rfl)

theorem cut246 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^61) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  exact rejectDead g 6 4 97 (by decide) (by decide) (by rfl)

theorem cut247 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^59) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (true,true,14)) := singleton 59 rfl hv
  subst v
  exact repeated g 6 4 97 83 (by decide) (by decide) (by decide) (8,7,1006) (by rfl) (by rfl)

theorem cut248 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^44) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact diverge g 4 3 51 4 2 47 11 (11,1664,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut249 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^63) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (true,true,15)) := singleton 63 rfl hv
  subst v
  exact rejectDead g 6 4 99 (by decide) (by decide) (by rfl)

theorem cut250 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) allChoices (2^9) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 3 50 2 4 50 11 (2,173,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut251 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^44) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact diverge g 2 3 50 2 4 50 11 (11,173,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut252 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^66) (2^8) := by
  intro hu hv hw
  have ev : v = (some (false,true,16)) := singleton 66 rfl hv
  subst v
  have ew : w = (some (false,false,2)) := singleton 8 rfl hw
  subst w
  exact diverge g 2 3 51 2 4 49 11 (16,346,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut253 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^64) (2^10) := by
  intro hu hv hw
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (false,true,2)) := singleton 10 rfl hw
  subst w
  exact diverge g 2 3 51 2 4 49 11 (16,346,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut254 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^49) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact diverge g 5 2 62 4 2 39 11 (12,6,59) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut255 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^58) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,14)) := singleton 58 rfl hv
  subst v
  exact rejectDead g 6 4 101 (by decide) (by decide) (by rfl)

theorem cut256 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^44) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact diverge g 2 3 49 2 4 53 11 (11,346,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut257 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^64) (2^1) := by
  intro hu hv hw
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  have ew : w = (some (true,false,0)) := singleton 1 rfl hw
  subst w
  exact diverge g 2 3 53 2 4 49 11 (16,346,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut258 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^44) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (false,false,11)) := singleton 44 rfl hw
  subst w
  exact diverge g 2 3 49 2 4 55 11 (11,346,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut259 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^13) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (true,false,3)) := singleton 13 rfl hw
  subst w
  exact diverge g 5 2 66 4 2 39 11 (3,6,59) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut260 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^53) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact diverge g 2 3 52 2 4 54 11 (3,695,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut261 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) allChoices (2^53) := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact diverge g 5 2 67 4 2 40 11 (3,13,29) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut262 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^9) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 5 55 2 4 53 11 (3,345,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut263 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^61) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (true,false,15)) := singleton 61 rfl hv
  subst v
  exact diverge g 2 5 55 2 4 61 11 (3,345,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut264 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^68) allChoices (2^49) := by
  intro hu hv hw
  have eu : u = (some (false,false,17)) := singleton 68 rfl hu
  subst u
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact rejectDelay g 4 3 102 3 4 78 0 (12,858,2) (by rfl) (by rfl) (by decide) (by decide) (Or.inr (fun eq => (by decide : ((9,1,244) : Packed) ≠ word 3 4) (Option.some.inj eq)))

theorem cut265 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^2) allChoices (2^49) := by
  intro hu hv hw
  have eu : u = (some (false,true,0)) := singleton 2 rfl hu
  subst u
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact rejectRay g 4 3 44 118 true 0 8 (0,208,3) (0,53373,3) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut266 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^49) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact diverge g 2 7 122 2 4 52 11 (12,693,2) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut267 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^46) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,11)) := singleton 46 rfl hv
  subst v
  exact rejectDead g 3 8 212 (by decide) (by decide) (by rfl)

theorem cut268 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^70) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,17)) := singleton 70 rfl hv
  subst v
  exact rejectRay g 3 8 212 1 true 0 1 (13,55180,0) (13,110361,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut269 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^68) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,false,17)) := singleton 68 rfl hv
  subst v
  exact rejectDead g 3 8 214 (by decide) (by decide) (by rfl)

theorem cut270 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^44) (2^62) allChoices := by
  intro hu hv hw
  have eu : u = (some (false,false,11)) := singleton 44 rfl hu
  subst u
  have ev : v = (some (false,true,15)) := singleton 62 rfl hv
  subst v
  exact rejectDead g 3 8 216 (by decide) (by decide) (by rfl)

theorem cut271 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^56) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,false,14)) := singleton 56 rfl hv
  subst v
  exact rejectRay g 3 4 219 1 true 0 1 (13,7124,0) (13,14249,0) (by rfl) (by rfl) (by rfl) (by decide) (by decide)

theorem cut272 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) (2^64) allChoices := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ev : v = (some (false,false,16)) := singleton 64 rfl hv
  subst v
  exact rejectDead g 3 4 265 (by decide) (by decide) (by rfl)

theorem cut273 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^3) allChoices (2^53) := by
  intro hu hv hw
  have eu : u = (some (true,true,0)) := singleton 3 rfl hu
  subst u
  have ew : w = (some (true,false,13)) := singleton 53 rfl hw
  subst w
  exact diverge g 2 5 154 2 2 158 11 (3,2807,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut274 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^45) allChoices (2^49) := by
  intro hu hv hw
  have eu : u = (some (true,false,11)) := singleton 45 rfl hu
  subst u
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact diverge g 2 3 273 2 6 273 11 (12,1406,7) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut275 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) allChoices (2^57) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ew : w = (some (true,false,14)) := singleton 57 rfl hw
  subst w
  exact rejectDelay g 2 3 354 2 9 374 9 (8,703,14) (by rfl) (by rfl) (by decide) (by decide) (Or.inl (by decide))

theorem cut276 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^9) allChoices (2^65) := by
  intro hu hv hw
  have eu : u = (some (true,false,2)) := singleton 9 rfl hu
  subst u
  have ew : w = (some (true,false,16)) := singleton 65 rfl hw
  subst w
  exact rejectDelay g 2 3 328 2 9 378 9 (16,2813,2) (by rfl) (by rfl) (by decide) (by decide) (Or.inl (by decide))

theorem cut277 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w (2^62) allChoices (2^49) := by
  intro hu hv hw
  have eu : u = (some (false,true,15)) := singleton 62 rfl hu
  subst u
  have ew : w = (some (true,false,12)) := singleton 49 rfl hw
  subst w
  exact diverge g 2 7 592 2 2 452 11 (3,49139,0) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem cut278 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^24) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,false,6)) := singleton 24 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 11 901 2 3 317 17 (6,5630,5) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut279 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^16) (2^11) := by
  intro hu hv hw
  have ev : v = (some (false,false,4)) := singleton 16 rfl hv
  subst v
  have ew : w = (some (true,true,2)) := singleton 11 rfl hw
  subst w
  exact diverge g 2 11 899 2 3 323 17 (4,22522,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

theorem cut280 {u v w : Choice} (g : Good (pivot u v w)) : ban u v w allChoices (2^18) (2^9) := by
  intro hu hv hw
  have ev : v = (some (false,true,4)) := singleton 18 rfl hv
  subst v
  have ew : w = (some (true,false,2)) := singleton 9 rfl hw
  subst w
  exact diverge g 2 11 899 2 3 323 17 (4,22522,1) (by rfl) (by rfl) (by decide) (by decide) (by decide) (Or.inr ⟨11,by decide,by decide⟩)

end LC18PivotSeal

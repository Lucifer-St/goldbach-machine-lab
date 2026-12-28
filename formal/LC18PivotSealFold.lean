import LC18PivotSealCuts0
import LC18PivotSealCuts1
import LC18PivotSealCuts2
import LC18PivotSealCuts3
import LC18PivotSealCuts4
import LC18PivotSealBoxes0
import LC18PivotSealBoxes1

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000


theorem bit {x : Choice} {m k : ℕ}
    (h : tag x = k) (e : m.testBit k = true) : m.testBit (tag x) = true := h.symm ▸ e

theorem guardQ {u v w : Choice} (g : Good (pivot u v w)) :
    tag u ∈ [2,3,9,44,45,62,68] :=
  remain u [4722366482869645213696,16,32,65536,73786976294838206464,590295810358705651712,1073741824,2147483648,274877906944,549755813888,18446744073709551616,36893488147419103232,17179869184,34359738368,1180591620717411303424,2361183241434822606848,2305843009213693952,536870912,4398046511104,8796093022208,33554432,9223372036854775808,67108864,64,128,134217728,147573952589676412928,262144,524288,8589934592,16384,288230376151711744,2,281474976710656,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968,68719476736,1099511627776,4294967296,268435456,16777216,1152921504606846976,72057594037927936,576460752303423488,4194304,1048576,8388608,2199023255552,256,1024,2048,1,144115188075855872,137438953472,131072,32768,2097152,8192,140737488355328,70368744177664,4096,562949953421312,9007199254740992] [2,3,9,44,45,62,68]
    ⟨fun f => cut010 g f (anyTag v) (anyTag w),
    fun f => cut011 g f (anyTag v) (anyTag w),
    fun f => cut012 g f (anyTag v) (anyTag w),
    fun f => cut013 g f (anyTag v) (anyTag w),
    fun f => cut014 g f (anyTag v) (anyTag w),
    fun f => cut015 g f (anyTag v) (anyTag w),
    fun f => cut016 g f (anyTag v) (anyTag w),
    fun f => cut017 g f (anyTag v) (anyTag w),
    fun f => cut018 g f (anyTag v) (anyTag w),
    fun f => cut019 g f (anyTag v) (anyTag w),
    fun f => cut020 g f (anyTag v) (anyTag w),
    fun f => cut021 g f (anyTag v) (anyTag w),
    fun f => cut022 g f (anyTag v) (anyTag w),
    fun f => cut023 g f (anyTag v) (anyTag w),
    fun f => cut024 g f (anyTag v) (anyTag w),
    fun f => cut025 g f (anyTag v) (anyTag w),
    fun f => cut026 g f (anyTag v) (anyTag w),
    fun f => cut027 g f (anyTag v) (anyTag w),
    fun f => cut028 g f (anyTag v) (anyTag w),
    fun f => cut029 g f (anyTag v) (anyTag w),
    fun f => cut030 g f (anyTag v) (anyTag w),
    fun f => cut031 g f (anyTag v) (anyTag w),
    fun f => cut032 g f (anyTag v) (anyTag w),
    fun f => cut033 g f (anyTag v) (anyTag w),
    fun f => cut034 g f (anyTag v) (anyTag w),
    fun f => cut035 g f (anyTag v) (anyTag w),
    fun f => cut036 g f (anyTag v) (anyTag w),
    fun f => cut042 g f (anyTag v) (anyTag w),
    fun f => cut043 g f (anyTag v) (anyTag w),
    fun f => cut044 g f (anyTag v) (anyTag w),
    fun f => cut055 g f (anyTag v) (anyTag w),
    fun f => cut056 g f (anyTag v) (anyTag w),
    fun f => cut084 g f (anyTag v) (anyTag w),
    fun f => cut085 g f (anyTag v) (anyTag w),
    fun f => cut086 g f (anyTag v) (anyTag w),
    fun f => cut087 g f (anyTag v) (anyTag w),
    fun f => cut088 g f (anyTag v) (anyTag w),
    fun f => cut089 g f (anyTag v) (anyTag w),
    fun f => cut090 g f (anyTag v) (anyTag w),
    fun f => cut091 g f (anyTag v) (anyTag w),
    fun f => cut092 g f (anyTag v) (anyTag w),
    fun f => cut093 g f (anyTag v) (anyTag w),
    fun f => cut094 g f (anyTag v) (anyTag w),
    fun f => cut095 g f (anyTag v) (anyTag w),
    fun f => cut096 g f (anyTag v) (anyTag w),
    fun f => cut097 g f (anyTag v) (anyTag w),
    fun f => cut098 g f (anyTag v) (anyTag w),
    fun f => cut099 g f (anyTag v) (anyTag w),
    fun f => cut100 g f (anyTag v) (anyTag w),
    fun f => cut101 g f (anyTag v) (anyTag w),
    fun f => cut102 g f (anyTag v) (anyTag w),
    fun f => cut103 g f (anyTag v) (anyTag w),
    fun f => cut104 g f (anyTag v) (anyTag w),
    fun f => cut105 g f (anyTag v) (anyTag w),
    fun f => cut106 g f (anyTag v) (anyTag w),
    fun f => cut107 g f (anyTag v) (anyTag w),
    fun f => cut108 g f (anyTag v) (anyTag w),
    fun f => cut109 g f (anyTag v) (anyTag w),
    fun f => cut110 g f (anyTag v) (anyTag w),
    fun f => cut111 g f (anyTag v) (anyTag w),
    fun f => cut112 g f (anyTag v) (anyTag w),
    fun f => cut113 g f (anyTag v) (anyTag w),
    fun f => cut115 g f (anyTag v) (anyTag w),
    fun f => cut116 g f (anyTag v) (anyTag w),
    fun f => cut117 g f (anyTag v) (anyTag w),
    fun f => cut118 g f (anyTag v) (anyTag w),trivial⟩ (by rfl)

theorem guardL {u v w : Choice} (g : Good (pivot u v w)) :
    Deny w 8577582291345471426813 :=
  fuse [4722366482869645213696,1,16,32,64,128,65536,262144,524288,16384,4,8,8589934592,70368744177664,140737488355328,35184372088832,281474976710656,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968,295147905179352825856,1180591620717411303424,2361183241434822606848,68719476736,274877906944,549755813888,1099511627776,4398046511104,8796093022208,2305843009213693952,4611686018427387904,4294967296,17179869184,34359738368,268435456,1073741824,2147483648,16777216,134217728,536870912,1152921504606846976,9223372036854775808,33554432,67108864,72057594037927936,288230376151711744,576460752303423488,4194304,1048576,8388608,4096,2097152,32768,2199023255552,131072,137438953472]
    ⟨fun f => cut000 g (anyTag u) (anyTag v) f,
    fun f => cut001 g (anyTag u) (anyTag v) f,
    fun f => cut002 g (anyTag u) (anyTag v) f,
    fun f => cut003 g (anyTag u) (anyTag v) f,
    fun f => cut004 g (anyTag u) (anyTag v) f,
    fun f => cut005 g (anyTag u) (anyTag v) f,
    fun f => cut006 g (anyTag u) (anyTag v) f,
    fun f => cut007 g (anyTag u) (anyTag v) f,
    fun f => cut008 g (anyTag u) (anyTag v) f,
    fun f => cut009 g (anyTag u) (anyTag v) f,
    fun f => cut037 g (anyTag u) (anyTag v) f,
    fun f => cut038 g (anyTag u) (anyTag v) f,
    fun f => cut039 g (anyTag u) (anyTag v) f,
    fun f => cut040 g (anyTag u) (anyTag v) f,
    fun f => cut041 g (anyTag u) (anyTag v) f,
    fun f => cut045 g (anyTag u) (anyTag v) f,
    fun f => cut046 g (anyTag u) (anyTag v) f,
    fun f => cut047 g (anyTag u) (anyTag v) f,
    fun f => cut048 g (anyTag u) (anyTag v) f,
    fun f => cut049 g (anyTag u) (anyTag v) f,
    fun f => cut050 g (anyTag u) (anyTag v) f,
    fun f => cut051 g (anyTag u) (anyTag v) f,
    fun f => cut052 g (anyTag u) (anyTag v) f,
    fun f => cut053 g (anyTag u) (anyTag v) f,
    fun f => cut054 g (anyTag u) (anyTag v) f,
    fun f => cut057 g (anyTag u) (anyTag v) f,
    fun f => cut058 g (anyTag u) (anyTag v) f,
    fun f => cut059 g (anyTag u) (anyTag v) f,
    fun f => cut060 g (anyTag u) (anyTag v) f,
    fun f => cut061 g (anyTag u) (anyTag v) f,
    fun f => cut062 g (anyTag u) (anyTag v) f,
    fun f => cut063 g (anyTag u) (anyTag v) f,
    fun f => cut064 g (anyTag u) (anyTag v) f,
    fun f => cut065 g (anyTag u) (anyTag v) f,
    fun f => cut066 g (anyTag u) (anyTag v) f,
    fun f => cut067 g (anyTag u) (anyTag v) f,
    fun f => cut068 g (anyTag u) (anyTag v) f,
    fun f => cut069 g (anyTag u) (anyTag v) f,
    fun f => cut070 g (anyTag u) (anyTag v) f,
    fun f => cut071 g (anyTag u) (anyTag v) f,
    fun f => cut072 g (anyTag u) (anyTag v) f,
    fun f => cut073 g (anyTag u) (anyTag v) f,
    fun f => cut074 g (anyTag u) (anyTag v) f,
    fun f => cut075 g (anyTag u) (anyTag v) f,
    fun f => cut076 g (anyTag u) (anyTag v) f,
    fun f => cut077 g (anyTag u) (anyTag v) f,
    fun f => cut078 g (anyTag u) (anyTag v) f,
    fun f => cut079 g (anyTag u) (anyTag v) f,
    fun f => cut080 g (anyTag u) (anyTag v) f,
    fun f => cut081 g (anyTag u) (anyTag v) f,
    fun f => cut082 g (anyTag u) (anyTag v) f,
    fun f => cut083 g (anyTag u) (anyTag v) f,
    fun f => cut114 g (anyTag u) (anyTag v) f,
    fun f => cut119 g (anyTag u) (anyTag v) f,
    fun f => cut120 g (anyTag u) (anyTag v) f,
    fun f => cut121 g (anyTag u) (anyTag v) f,
    fun f => cut122 g (anyTag u) (anyTag v) f,
    fun f => cut123 g (anyTag u) (anyTag v) f,trivial⟩

theorem L2 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 2) :
    tag w ∈ [1,8,9,10,11] :=
  remain w [8577582291345471426813,8192,144115188075855872,18446744073709551616,36893488147419103232,73786976294838206464,147573952589676412928,590295810358705651712,9007199254740992,17592186044416,562949953421312] [1,8,9,10,11]
    ⟨guardL g,
    fun f => cut140 g (bit hu rfl) (anyTag v) f,
    fun f => cut141 g (bit hu rfl) (anyTag v) f,
    fun f => cut142 g (bit hu rfl) (anyTag v) f,
    fun f => cut143 g (bit hu rfl) (anyTag v) f,
    fun f => cut144 g (bit hu rfl) (anyTag v) f,
    fun f => cut145 g (bit hu rfl) (anyTag v) f,
    fun f => cut158 g (bit hu rfl) (anyTag v) f,
    fun f => cut238 g (bit hu rfl) (anyTag v) f,
    fun f => cut248 g (bit hu rfl) (anyTag v) f,
    fun f => cut265 g (bit hu rfl) (anyTag v) f,trivial⟩ (by rfl)

theorem L3 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 3) :
    tag w ∈ [1,8,9,10,11,13,44] :=
  remain w [8577582291345471426813,18446744073709551616,36893488147419103232,73786976294838206464,147573952589676412928,590295810358705651712,144115188075855872,562949953421312,9007199254740992] [1,8,9,10,11,13,44]
    ⟨guardL g,
    fun f => cut146 g (bit hu rfl) (anyTag v) f,
    fun f => cut147 g (bit hu rfl) (anyTag v) f,
    fun f => cut148 g (bit hu rfl) (anyTag v) f,
    fun f => cut149 g (bit hu rfl) (anyTag v) f,
    fun f => cut159 g (bit hu rfl) (anyTag v) f,
    fun f => cut222 g (bit hu rfl) (anyTag v) f,
    fun f => cut266 g (bit hu rfl) (anyTag v) f,
    fun f => cut273 g (bit hu rfl) (anyTag v) f,trivial⟩ (by rfl)

theorem L9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) :
    tag w ∈ [1,8,10,11,13,44,49,53,66,69] :=
  remain w [8577582291345471426813,147573952589676412928,18446744073709551616,512,144115188075855872,36893488147419103232] [1,8,10,11,13,44,49,53,66,69]
    ⟨guardL g,
    fun f => cut167 g (bit hu rfl) (anyTag v) f,
    fun f => cut181 g (bit hu rfl) (anyTag v) f,
    fun f => cut250 g (bit hu rfl) (anyTag v) f,
    fun f => cut275 g (bit hu rfl) (anyTag v) f,
    fun f => cut276 g (bit hu rfl) (anyTag v) f,trivial⟩ (by rfl)

theorem L44 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) :
    tag w ∈ [1,9,10,11,64,65,67] :=
  remain w [8577582291345471426813,73786976294838206464,590295810358705651712,256,144115188075855872,17592186044416,562949953421312,8192,9007199254740992] [1,9,10,11,64,65,67]
    ⟨guardL g,
    fun f => cut124 g (bit hu rfl) (anyTag v) f,
    fun f => cut126 g (bit hu rfl) (anyTag v) f,
    fun f => cut132 g (bit hu rfl) (anyTag v) f,
    fun f => cut137 g (bit hu rfl) (anyTag v) f,
    fun f => cut251 g (bit hu rfl) (anyTag v) f,
    fun f => cut254 g (bit hu rfl) (anyTag v) f,
    fun f => cut259 g (bit hu rfl) (anyTag v) f,
    fun f => cut261 g (bit hu rfl) (anyTag v) f,trivial⟩ (by rfl)

theorem L45 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 45) :
    tag w ∈ [13,44] :=
  remain w [8577582291345471426813,18446744073709551616,147573952589676412928,256,590295810358705651712,36893488147419103232,1024,2048,73786976294838206464,144115188075855872,2,9007199254740992,512,562949953421312] [13,44]
    ⟨guardL g,
    fun f => cut127 g (bit hu rfl) (anyTag v) f,
    fun f => cut128 g (bit hu rfl) (anyTag v) f,
    fun f => cut133 g (bit hu rfl) (anyTag v) f,
    fun f => cut138 g (bit hu rfl) (anyTag v) f,
    fun f => cut150 g (bit hu rfl) (anyTag v) f,
    fun f => cut182 g (bit hu rfl) (anyTag v) f,
    fun f => cut183 g (bit hu rfl) (anyTag v) f,
    fun f => cut210 g (bit hu rfl) (anyTag v) f,
    fun f => cut228 g (bit hu rfl) (anyTag v) f,
    fun f => cut236 g (bit hu rfl) (anyTag v) f,
    fun f => cut260 g (bit hu rfl) (anyTag v) f,
    fun f => cut262 g (bit hu rfl) (anyTag v) f,
    fun f => cut274 g (bit hu rfl) (anyTag v) f,trivial⟩ (by rfl)

theorem L62 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 62) :
    tag w ∈ [1,8,9,10,11] :=
  remain w [8577582291345471426813,18446744073709551616,73786976294838206464,147573952589676412928,36893488147419103232,590295810358705651712,8192,144115188075855872,9007199254740992,17592186044416,562949953421312] [1,8,9,10,11]
    ⟨guardL g,
    fun f => cut168 g (bit hu rfl) (anyTag v) f,
    fun f => cut169 g (bit hu rfl) (anyTag v) f,
    fun f => cut170 g (bit hu rfl) (anyTag v) f,
    fun f => cut184 g (bit hu rfl) (anyTag v) f,
    fun f => cut193 g (bit hu rfl) (anyTag v) f,
    fun f => cut204 g (bit hu rfl) (anyTag v) f,
    fun f => cut232 g (bit hu rfl) (anyTag v) f,
    fun f => cut239 g (bit hu rfl) (anyTag v) f,
    fun f => cut258 g (bit hu rfl) (anyTag v) f,
    fun f => cut277 g (bit hu rfl) (anyTag v) f,trivial⟩ (by rfl)

theorem L68 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 68) :
    tag w ∈ [1,8,9,10,11] :=
  remain w [8577582291345471426813,36893488147419103232,73786976294838206464,18446744073709551616,590295810358705651712,8192,147573952589676412928,144115188075855872,17592186044416,562949953421312,9007199254740992] [1,8,9,10,11]
    ⟨guardL g,
    fun f => cut160 g (bit hu rfl) (anyTag v) f,
    fun f => cut161 g (bit hu rfl) (anyTag v) f,
    fun f => cut171 g (bit hu rfl) (anyTag v) f,
    fun f => cut185 g (bit hu rfl) (anyTag v) f,
    fun f => cut194 g (bit hu rfl) (anyTag v) f,
    fun f => cut195 g (bit hu rfl) (anyTag v) f,
    fun f => cut230 g (bit hu rfl) (anyTag v) f,
    fun f => cut256 g (bit hu rfl) (anyTag v) f,
    fun f => cut264 g (bit hu rfl) (anyTag v) f,
    fun f => cut289 g (bit hu rfl) (anyTag v) f,trivial⟩ (by rfl)

theorem U9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 9) :
    Deny v 4152895387556644913156 :=
  fuse [4,1180591620717411303424,2361183241434822606848,590295810358705651712,70368744177664,2305843009213693952,72057594037927936,18446744073709551616]
    ⟨fun f => cut131 g (bit hu rfl) f (anyTag w),
    fun f => cut134 g (bit hu rfl) f (anyTag w),
    fun f => cut135 g (bit hu rfl) f (anyTag w),
    fun f => cut139 g (bit hu rfl) f (anyTag w),
    fun f => cut237 g (bit hu rfl) f (anyTag w),
    fun f => cut263 g (bit hu rfl) f (anyTag w),
    fun f => cut271 g (bit hu rfl) f (anyTag w),
    fun f => cut272 g (bit hu rfl) f (anyTag w),trivial⟩

theorem U44 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 44) :
    Deny v 1492889303646535155714 :=
  fuse [2,144115188075855872,2305843009213693952,576460752303423488,9223372036854775808,288230376151711744,70368744177664,1180591620717411303424,295147905179352825856,4611686018427387904]
    ⟨fun f => cut244 g (bit hu rfl) f (anyTag w),
    fun f => cut245 g (bit hu rfl) f (anyTag w),
    fun f => cut246 g (bit hu rfl) f (anyTag w),
    fun f => cut247 g (bit hu rfl) f (anyTag w),
    fun f => cut249 g (bit hu rfl) f (anyTag w),
    fun f => cut255 g (bit hu rfl) f (anyTag w),
    fun f => cut267 g (bit hu rfl) f (anyTag w),
    fun f => cut268 g (bit hu rfl) f (anyTag w),
    fun f => cut269 g (bit hu rfl) f (anyTag w),
    fun f => cut270 g (bit hu rfl) f (anyTag w),trivial⟩

theorem W1 {u v w : Choice} (g : Good (pivot u v w)) (hw : tag w = 1) :
    Deny v 1512344889221147787783 :=
  fuse [35184372088832,2,70368744177664,4,1,1180591620717411303424,295147905179352825856,4611686018427387904,2305843009213693952,1152921504606846976,9223372036854775808,576460752303423488,288230376151711744,512,18446744073709551616]
    ⟨fun f => cut130 g (anyTag u) f (bit hw rfl),
    fun f => cut173 g (anyTag u) f (bit hw rfl),
    fun f => cut178 g (anyTag u) f (bit hw rfl),
    fun f => cut179 g (anyTag u) f (bit hw rfl),
    fun f => cut180 g (anyTag u) f (bit hw rfl),
    fun f => cut189 g (anyTag u) f (bit hw rfl),
    fun f => cut190 g (anyTag u) f (bit hw rfl),
    fun f => cut199 g (anyTag u) f (bit hw rfl),
    fun f => cut201 g (anyTag u) f (bit hw rfl),
    fun f => cut202 g (anyTag u) f (bit hw rfl),
    fun f => cut221 g (anyTag u) f (bit hw rfl),
    fun f => cut225 g (anyTag u) f (bit hw rfl),
    fun f => cut226 g (anyTag u) f (bit hw rfl),
    fun f => cut234 g (anyTag u) f (bit hw rfl),
    fun f => cut257 g (anyTag u) f (bit hw rfl),trivial⟩

theorem W8 {u v w : Choice} (g : Good (pivot u v w)) (hw : tag w = 8) :
    Deny v 2147604603075148382724 :=
  fuse [70368744177664,4,1180591620717411303424,4611686018427387904,512,295147905179352825856,590295810358705651712,576460752303423488,288230376151711744,2305843009213693952,73786976294838206464]
    ⟨fun f => cut125 g (anyTag u) f (bit hw rfl),
    fun f => cut153 g (anyTag u) f (bit hw rfl),
    fun f => cut163 g (anyTag u) f (bit hw rfl),
    fun f => cut175 g (anyTag u) f (bit hw rfl),
    fun f => cut187 g (anyTag u) f (bit hw rfl),
    fun f => cut198 g (anyTag u) f (bit hw rfl),
    fun f => cut207 g (anyTag u) f (bit hw rfl),
    fun f => cut215 g (anyTag u) f (bit hw rfl),
    fun f => cut217 g (anyTag u) f (bit hw rfl),
    fun f => cut243 g (anyTag u) f (bit hw rfl),
    fun f => cut252 g (anyTag u) f (bit hw rfl),trivial⟩

theorem W9 {u v w : Choice} (g : Good (pivot u v w)) (hw : tag w = 9) :
    Deny v 2071823693306990444672 :=
  fuse [35184372088832,295147905179352825856,70368744177664,4611686018427387904,1180591620717411303424,590295810358705651712,8589934592,1152921504606846976,4503599627370496,16777216,262144,16384,18014398509481984,128,1125899906842624,68719476736]
    ⟨fun f => cut156 g (anyTag u) f (bit hw rfl),
    fun f => cut164 g (anyTag u) f (bit hw rfl),
    fun f => cut176 g (anyTag u) f (bit hw rfl),
    fun f => cut188 g (anyTag u) f (bit hw rfl),
    fun f => cut197 g (anyTag u) f (bit hw rfl),
    fun f => cut213 g (anyTag u) f (bit hw rfl),
    fun f => cut219 g (anyTag u) f (bit hw rfl),
    fun f => cut235 g (anyTag u) f (bit hw rfl),
    fun f => cut242 g (anyTag u) f (bit hw rfl),
    fun f => cut278 g (anyTag u) f (bit hw rfl),
    fun f => cut280 g (anyTag u) f (bit hw rfl),
    fun f => cut282 g (anyTag u) f (bit hw rfl),
    fun f => cut284 g (anyTag u) f (bit hw rfl),
    fun f => cut285 g (anyTag u) f (bit hw rfl),
    fun f => cut287 g (anyTag u) f (bit hw rfl),
    fun f => cut288 g (anyTag u) f (bit hw rfl),trivial⟩

theorem W10 {u v w : Choice} (g : Good (pivot u v w)) (hw : tag w = 10) :
    Deny v 1511191932532168851974 :=
  fuse [70368744177664,4,1180591620717411303424,295147905179352825856,2,4611686018427387904,2305843009213693952,9223372036854775808,576460752303423488,288230376151711744,512,18446744073709551616]
    ⟨fun f => cut154 g (anyTag u) f (bit hw rfl),
    fun f => cut155 g (anyTag u) f (bit hw rfl),
    fun f => cut165 g (anyTag u) f (bit hw rfl),
    fun f => cut166 g (anyTag u) f (bit hw rfl),
    fun f => cut172 g (anyTag u) f (bit hw rfl),
    fun f => cut177 g (anyTag u) f (bit hw rfl),
    fun f => cut200 g (anyTag u) f (bit hw rfl),
    fun f => cut209 g (anyTag u) f (bit hw rfl),
    fun f => cut214 g (anyTag u) f (bit hw rfl),
    fun f => cut216 g (anyTag u) f (bit hw rfl),
    fun f => cut233 g (anyTag u) f (bit hw rfl),
    fun f => cut253 g (anyTag u) f (bit hw rfl),trivial⟩

theorem W11 {u v w : Choice} (g : Good (pivot u v w)) (hw : tag w = 11) :
    Deny v 2081892897571534344204 :=
  fuse [35184372088832,70368744177664,4,8,1180591620717411303424,4611686018427387904,1152921504606846976,295147905179352825856,590295810358705651712,9223372036854775808,288230376151711744,576460752303423488,65536,4096,4503599627370496,281474976710656]
    ⟨fun f => cut129 g (anyTag u) f (bit hw rfl),
    fun f => cut151 g (anyTag u) f (bit hw rfl),
    fun f => cut152 g (anyTag u) f (bit hw rfl),
    fun f => cut157 g (anyTag u) f (bit hw rfl),
    fun f => cut162 g (anyTag u) f (bit hw rfl),
    fun f => cut174 g (anyTag u) f (bit hw rfl),
    fun f => cut192 g (anyTag u) f (bit hw rfl),
    fun f => cut196 g (anyTag u) f (bit hw rfl),
    fun f => cut206 g (anyTag u) f (bit hw rfl),
    fun f => cut208 g (anyTag u) f (bit hw rfl),
    fun f => cut212 g (anyTag u) f (bit hw rfl),
    fun f => cut218 g (anyTag u) f (bit hw rfl),
    fun f => cut279 g (anyTag u) f (bit hw rfl),
    fun f => cut281 g (anyTag u) f (bit hw rfl),
    fun f => cut283 g (anyTag u) f (bit hw rfl),
    fun f => cut286 g (anyTag u) f (bit hw rfl),trivial⟩

theorem W13 {u v w : Choice} (g : Good (pivot u v w)) (hw : tag w = 13) :
    Deny v 1482657125293149388806 :=
  fuse [70368744177664,4,1180591620717411303424,295147905179352825856,4611686018427387904,2,2305843009213693952]
    ⟨fun f => cut211 g (anyTag u) f (bit hw rfl),
    fun f => cut220 g (anyTag u) f (bit hw rfl),
    fun f => cut223 g (anyTag u) f (bit hw rfl),
    fun f => cut224 g (anyTag u) f (bit hw rfl),
    fun f => cut227 g (anyTag u) f (bit hw rfl),
    fun f => cut240 g (anyTag u) f (bit hw rfl),
    fun f => cut241 g (anyTag u) f (bit hw rfl),trivial⟩

theorem W44 {u v w : Choice} (g : Good (pivot u v w)) (hw : tag w = 44) :
    Deny v 1482657125293149388806 :=
  fuse [70368744177664,2,4,295147905179352825856,2305843009213693952,1180591620717411303424,4611686018427387904]
    ⟨fun f => cut136 g (anyTag u) f (bit hw rfl),
    fun f => cut186 g (anyTag u) f (bit hw rfl),
    fun f => cut191 g (anyTag u) f (bit hw rfl),
    fun f => cut203 g (anyTag u) f (bit hw rfl),
    fun f => cut205 g (anyTag u) f (bit hw rfl),
    fun f => cut229 g (anyTag u) f (bit hw rfl),
    fun f => cut231 g (anyTag u) f (bit hw rfl),trivial⟩


end LC18PivotSeal

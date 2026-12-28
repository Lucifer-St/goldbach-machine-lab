import LC18PivotSealFold

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem blocked62_1 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 62) (hw : tag w = 1) : False :=
  exhaust v [1512344889221147787783,140737488355328,144115188075855872,36893488147419103232,73786976294838206464,147573952589676412928,590295810358705651712,7083621535607901126648,7083693593201939051992]
    ⟨W1 g hw,
    fun f => cut333 g (bit hu rfl) f (bit hw rfl),
    fun f => cut345 g (bit hu rfl) f (bit hw rfl),
    fun f => cut348 g (bit hu rfl) f (bit hw rfl),
    fun f => cut351 g (bit hu rfl) f (bit hw rfl),
    fun f => cut354 g (bit hu rfl) f (bit hw rfl),
    fun f => cut357 g (bit hu rfl) f (bit hw rfl),
    fun f => prev005 g (bit hu rfl) f (bit hw rfl),
    fun f => prev051 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked62_8 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 62) (hw : tag w = 8) : False :=
  exhaust v [2147604603075148382724,2,144115188075855872,18446744073709551616,36893488147419103232,7083621676345389481976,7240418842642246267336,7083693565714148357584,7083621711529761568216,7084774597849996326360,7083621513590556587473]
    ⟨W8 g hw,
    fun f => cut365 g (bit hu rfl) f (bit hw rfl),
    fun f => cut420 g (bit hu rfl) f (bit hw rfl),
    fun f => cut425 g (bit hu rfl) f (bit hw rfl),
    fun f => cut427 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev016 g (bit hu rfl) f (bit hw rfl),
    fun f => prev014 g (bit hu rfl) f (bit hw rfl),
    fun f => prev018 g (bit hu rfl) f (bit hw rfl),
    fun f => prev025 g (bit hu rfl) f (bit hw rfl),
    fun f => prev048 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked62_9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 62) (hw : tag w = 9) : False :=
  exhaust v [2071823693306990444672,2,4,72057594037927936,288230376151711744,2305843009213693952,9223372036854775808,18446744073709551616,36893488147419103232,73786976294838206464,147573952589676412928,7083621676345389481976,4723014731808525775553,7083765633203790934248]
    ⟨W9 g hw,
    fun f => cut436 g (bit hu rfl) f (bit hw rfl),
    fun f => cut441 g (bit hu rfl) f (bit hw rfl),
    fun f => cut488 g (bit hu rfl) f (bit hw rfl),
    fun f => cut492 g (bit hu rfl) f (bit hw rfl),
    fun f => cut497 g (bit hu rfl) f (bit hw rfl),
    fun f => cut500 g (bit hu rfl) f (bit hw rfl),
    fun f => cut503 g (bit hu rfl) f (bit hw rfl),
    fun f => cut505 g (bit hu rfl) f (bit hw rfl),
    fun f => cut508 g (bit hu rfl) f (bit hw rfl),
    fun f => cut511 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev033 g (bit hu rfl) f (bit hw rfl),
    fun f => prev056 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked62_10 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 62) (hw : tag w = 10) : False :=
  exhaust v [1511191932532168851974,144115188075855872,36893488147419103232,73786976294838206464,147573952589676412928,590295810358705651712,7083621676345389481976,7083693565714148357584,7083621711529761568216,7084774597849996326360,7083621676345389479129]
    ⟨W10 g hw,
    fun f => cut569 g (bit hu rfl) f (bit hw rfl),
    fun f => cut573 g (bit hu rfl) f (bit hw rfl),
    fun f => cut576 g (bit hu rfl) f (bit hw rfl),
    fun f => cut579 g (bit hu rfl) f (bit hw rfl),
    fun f => cut581 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev014 g (bit hu rfl) f (bit hw rfl),
    fun f => prev018 g (bit hu rfl) f (bit hw rfl),
    fun f => prev025 g (bit hu rfl) f (bit hw rfl),
    fun f => prev041 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked62_11 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 62) (hw : tag w = 11) : False :=
  exhaust v [2081892897571534344204,1,2,144115188075855872,2305843009213693952,18446744073709551616,36893488147419103232,73786976294838206464,147573952589676412928,7083621676345389481976,7083693565714148357584]
    ⟨W11 g hw,
    fun f => cut586 g (bit hu rfl) f (bit hw rfl),
    fun f => cut591 g (bit hu rfl) f (bit hw rfl),
    fun f => cut642 g (bit hu rfl) f (bit hw rfl),
    fun f => cut646 g (bit hu rfl) f (bit hw rfl),
    fun f => cut649 g (bit hu rfl) f (bit hw rfl),
    fun f => cut651 g (bit hu rfl) f (bit hw rfl),
    fun f => cut654 g (bit hu rfl) f (bit hw rfl),
    fun f => cut657 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev014 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem row62 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 62) : False := by
  have hw := L62 g hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw|hw|hw|hw|hw
  · exact blocked62_1 g hu hw
  · exact blocked62_8 g hu hw
  · exact blocked62_9 g hu hw
  · exact blocked62_10 g hu hw
  · exact blocked62_11 g hu hw

theorem blocked68_1 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 68) (hw : tag w = 1) : False :=
  exhaust v [1512344889221147787783,140737488355328,144115188075855872,36893488147419103232,73786976294838206464,147573952589676412928,590295810358705651712,7083621535607901126648,7083693593201939051992]
    ⟨W1 g hw,
    fun f => cut334 g (bit hu rfl) f (bit hw rfl),
    fun f => cut346 g (bit hu rfl) f (bit hw rfl),
    fun f => cut349 g (bit hu rfl) f (bit hw rfl),
    fun f => cut352 g (bit hu rfl) f (bit hw rfl),
    fun f => cut355 g (bit hu rfl) f (bit hw rfl),
    fun f => cut358 g (bit hu rfl) f (bit hw rfl),
    fun f => prev004 g (bit hu rfl) f (bit hw rfl),
    fun f => prev020 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked68_8 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 68) (hw : tag w = 8) : False :=
  exhaust v [2147604603075148382724,2,144115188075855872,36893488147419103232,7083621676345389481976,7240419018564106711496,7103221183594031478232,7083693565714148357584,7083621676345389479385]
    ⟨W8 g hw,
    fun f => cut366 g (bit hu rfl) f (bit hw rfl),
    fun f => cut421 g (bit hu rfl) f (bit hw rfl),
    fun f => cut428 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev057 g (bit hu rfl) f (bit hw rfl),
    fun f => prev017 g (bit hu rfl) f (bit hw rfl),
    fun f => prev014 g (bit hu rfl) f (bit hw rfl),
    fun f => prev022 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked68_9 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 68) (hw : tag w = 9) : False :=
  exhaust v [2071823693306990444672,1,2,4,72057594037927936,288230376151711744,2305843009213693952,9223372036854775808,36893488147419103232,73786976294838206464,147573952589676412928,7083621676345389481976,7083765633203790934248,7084198119505506859496,7103221332028101227984]
    ⟨W9 g hw,
    fun f => cut433 g (bit hu rfl) f (bit hw rfl),
    fun f => cut437 g (bit hu rfl) f (bit hw rfl),
    fun f => cut442 g (bit hu rfl) f (bit hw rfl),
    fun f => cut489 g (bit hu rfl) f (bit hw rfl),
    fun f => cut493 g (bit hu rfl) f (bit hw rfl),
    fun f => cut498 g (bit hu rfl) f (bit hw rfl),
    fun f => cut501 g (bit hu rfl) f (bit hw rfl),
    fun f => cut506 g (bit hu rfl) f (bit hw rfl),
    fun f => cut509 g (bit hu rfl) f (bit hw rfl),
    fun f => cut512 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev034 g (bit hu rfl) f (bit hw rfl),
    fun f => prev036 g (bit hu rfl) f (bit hw rfl),
    fun f => prev039 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked68_10 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 68) (hw : tag w = 10) : False :=
  exhaust v [1511191932532168851974,144115188075855872,36893488147419103232,73786976294838206464,590295810358705651712,7083621676345389481976,7240419018564106711496,7083693565714148357584,7103221183594031478232,7083621676345389479385]
    ⟨W10 g hw,
    fun f => cut570 g (bit hu rfl) f (bit hw rfl),
    fun f => cut574 g (bit hu rfl) f (bit hw rfl),
    fun f => cut577 g (bit hu rfl) f (bit hw rfl),
    fun f => cut582 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev057 g (bit hu rfl) f (bit hw rfl),
    fun f => prev014 g (bit hu rfl) f (bit hw rfl),
    fun f => prev017 g (bit hu rfl) f (bit hw rfl),
    fun f => prev022 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem blocked68_11 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 68) (hw : tag w = 11) : False :=
  exhaust v [2081892897571534344204,1,2,144115188075855872,2305843009213693952,36893488147419103232,73786976294838206464,7083621676345389481976,7083693565714148357584,7103221183594031478232,7240418877826618356168]
    ⟨W11 g hw,
    fun f => cut587 g (bit hu rfl) f (bit hw rfl),
    fun f => cut592 g (bit hu rfl) f (bit hw rfl),
    fun f => cut643 g (bit hu rfl) f (bit hw rfl),
    fun f => cut647 g (bit hu rfl) f (bit hw rfl),
    fun f => cut652 g (bit hu rfl) f (bit hw rfl),
    fun f => cut655 g (bit hu rfl) f (bit hw rfl),
    fun f => prev001 g (bit hu rfl) f (bit hw rfl),
    fun f => prev014 g (bit hu rfl) f (bit hw rfl),
    fun f => prev017 g (bit hu rfl) f (bit hw rfl),
    fun f => prev058 g (bit hu rfl) f (bit hw rfl),trivial⟩ (by rfl)

theorem row68 {u v w : Choice} (g : Good (pivot u v w)) (hu : tag u = 68) : False := by
  have hw := L68 g hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw|hw|hw|hw|hw
  · exact blocked68_1 g hu hw
  · exact blocked68_8 g hu hw
  · exact blocked68_9 g hu hw
  · exact blocked68_10 g hu hw
  · exact blocked68_11 g hu hw


end LC18PivotSeal

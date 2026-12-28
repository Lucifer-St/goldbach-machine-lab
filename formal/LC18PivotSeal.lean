import LC18PivotSealClose0
import LC18PivotSealClose1

/- Generated locally by lc18pspr_gen.py. The reduction of each finite
witness is checked by the Lean kernel. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem reject {u v w : Choice} (g : Good (pivot u v w)) : False := by
  have hu := guardQ g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with hu|hu|hu|hu|hu|hu|hu
  · exact row2 g hu
  · exact row3 g hu
  · exact row9 g hu
  · exact row44 g hu
  · exact row45 g hu
  · exact row62 g hu
  · exact row68 g hu


theorem result (q c l : Choice) : ¬ PairRules (pivot q c l) 11 :=
  fun h => reject (laws h)

end LC18PivotSeal

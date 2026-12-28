import LC18BypassBack

/- Local LC17 pivot, lc17pivot.json. The three slots Q0, C0, L0
are arbitrary, including missing transitions. B0 still halts.
Use the already verified LC18Bypass tools and TMBridge's tape model.
See TMBridge for the Cryptids acknowledgements. -/
namespace LC18PivotSeal
open TMBridge LC18Bypass

def fixedRows : Machine := ![
  (some (false,true,11),some (false,true,16)),
  (none,some (true,false,2)),
  (none,some (false,true,3)),
  (some (false,false,4),some (true,true,3)),
  (some (true,true,1),some (true,false,5)),
  (some (false,false,6),some (false,false,5)),
  (some (true,false,7),some (true,false,6)),
  (some (false,true,8),some (false,true,9)),
  (some (false,true,10),some (true,true,8)),
  (some (false,true,12),some (true,true,9)),
  (some (false,true,13),some (true,true,0)),
  (none,some (false,true,2)),
  (some (true,true,12),some (true,false,4)),
  (some (true,true,13),some (true,true,3)),
  (some (true,true,15),some (true,false,14)),
  (some (false,false,17),some (true,false,15)),
  (none,some (true,false,16)),
  (some (false,true,0),some (true,true,8))]

def pivot (q c l : Choice) : Machine := fun i =>
  if i=16 then (q,(fixedRows i).2) else if i=2 then (c,(fixedRows i).2)
  else if i=11 then (l,(fixedRows i).2) else fixedRows i

private def absAt (s : State) (x : ℤ) (w : ℤ → Bool) : Cfg := (s,fun i => w (i+x))

private theorem oneAt {M : Machine} {s z : State} {r b a : Bool}
    (x : ℤ) (l u : ℤ → Bool)
    (move : readSlot M (s,b) = some (a,r,z))
    (cur : l x = b) (wr : u x = a)
    (agree : ∀ i, i ≠ x → l i = u i) :
    step M (absAt s x l) = some (absAt z (x + if r then 1 else -1) u) := by
  change ((if l (0+x) then (M s).2 else (M s).1).map
    fun (u,d,t) => (t, fun i => let j := i + if d then (1:ℤ) else -1; if j=0 then u else l (j+x))) = _
  rw [Int.zero_add,cur]
  change (readSlot M (s,b)).map _ = _
  rw [move,Option.map_some]
  refine congrArg some (Prod.ext rfl (funext fun i => ?_))
  let y : ℤ := if r then 1 else -1
  change (if i+y = 0 then a else l (i+y+x)) = u (i+(x+y))
  rw [show i+(x+y)=i+y+x by omega]
  split
  · rw [show i+y+x=x by omega]; exact wr.symm
  · exact agree _ (by omega)


theorem four (q c l : Choice) (n : ℕ) :
    run (pivot q c l) (pair 11 1 n) 4 = some (output 1 (n+1)) := by
  let x := (pair 11 1 n).2
  let y := fun i : ℤ => if i=0 then false else x i
  let z := fun i : ℤ => if i=1 then false else y i
  have t0 : x 0 = true := rfl
  have t1 : y 1 = true := rfl
  have t2 : z 2 = false := rfl
  have a : run (pivot q c l) (pair 11 1 n) 1 = some (absAt 2 1 y) := by
    have start : pair 11 1 n = absAt 11 0 x := by simp [absAt,x,pair]
    rw [start]
    exact oneAt (M:=pivot q c l) (s:=11) (z:=2) (b:=true) (a:=false) (r:=true)
      0 x y rfl t0 rfl (fun i ne => by simp only [y,ite_eq_right ne])
  have b : run (pivot q c l) (absAt 2 1 y) 1 = some (absAt 3 2 z) :=
    oneAt (M:=pivot q c l) (s:=2) (z:=3) (b:=true) (a:=false) (r:=true)
      1 y z rfl t1 rfl (fun i ne => by simp only [z,ite_eq_right ne])
  have d : run (pivot q c l) (absAt 3 2 z) 1 = some (absAt 4 1 z) :=
    oneAt (M:=pivot q c l) (s:=3) (z:=4) (b:=false) (a:=false) (r:=false)
      2 z z rfl t2 t2 (fun _ _ => rfl)
  have e : run (pivot q c l) (absAt 4 1 z) 1 = some (absAt 1 2 y) :=
    oneAt (M:=pivot q c l) (s:=4) (z:=1) (b:=false) (a:=true) (r:=true)
      1 z y rfl rfl t1 (fun i ne => by simp only [z,ite_eq_right ne])
  have last : absAt 1 2 y = output 1 (n+1) := by
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only [absAt,y,x,pair,output]
    split
    · exact (decide_eq_false (by omega)).symm
    · exact decide_eq_decide.mpr (by omega)
  rw [show 4=1+3 by rfl,LC18NoCycle.splice a,show 3=1+2 by rfl,LC18NoCycle.splice b,
    show 2=1+1 by rfl,LC18NoCycle.splice d,e,last]

theorem laws {q c l : Choice} (h : PairRules (pivot q c l) 11) : Good (pivot q c l) :=
  ⟨h,fun n _ => ⟨4,by decide,four q c l n⟩,stopBlank _ 1 rfl⟩

/-- k is the number of required pair transitions *after* the first. -/
def followsPair (a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,p,q => decide (2 ≤ p ∧ 2 ≤ q ∧ next p q = (a,b))
  | k+1,p,q => decide (2 ≤ p ∧ 2 ≤ q) &&
      followsPair a b k (next p q).1 (next p q).2

theorem ordered {M : Machine} (g : Good M) (p q a b k : ℕ)
    (h : followsPair a b k p q = true) : ReachPos M (pair 11 p q) (pair 11 a b) := by
  induction k generalizing p q with
  | zero =>
    simp only [followsPair,decide_eq_true_eq] at h
    have r := must g p q h.1 h.2.1
    rw [h.2.2] at r
    exact r
  | succ k ih =>
    simp only [followsPair,Bool.and_eq_true,decide_eq_true_eq] at h
    exact LC18Order.join (must g p q h.1.1 h.1.2) (ih _ _ h.2)

theorem rejectDelay {M : Machine} (g : Good M) (p q i a b j k : ℕ) (z : Packed)
    (one : packedRun M (word p q) i = some z)
    (two : packedRun M (word a b) j = some z)
    (bound : 1 ≤ p ∧ 2 ≤ q)
    (h : followsPair a b k p q = true)
    (bad : i ≤ j ∨ packedRun M (word p q) (i-j) ≠ some (word a b)) : False := by
  have endpt := ordered g p q a b k h
  obtain ⟨lt,atX⟩ := LC18NoCycle.forcedDelay g.rules g.unit g.stop p q
    bound.1 bound.2 endpt (start one) (start two)
  rcases bad with le | miss
  · omega
  · exact miss (complete (by rw [view,view]; exact atX))

/-- A mask denotes precisely the allowed values of one choice. -/
def ban (q c l : Choice) (A B C : ℕ) :=
  A.testBit (tag q) = true → B.testBit (tag c) = true → C.testBit (tag l) = true → False

def Deny (x : Choice) (mask : ℕ) := mask.testBit (tag x) = true → False

def Denials (x : Choice) : List ℕ → Prop
  | [] => True
  | b::bs => Deny x b ∧ Denials x bs

def union : List ℕ → ℕ
  | [] => 0
  | b::bs => b ||| union bs

theorem fuse {x : Choice} (bs : List ℕ) (h : Denials x bs) :
    Deny x (union bs) := by
  intro hit
  induction bs with
  | nil => rw [union,Nat.zero_testBit] at hit; contradiction
  | cons b bs ih =>
    rw [Denials] at h
    rw [union,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim h.1 (ih h.2)

theorem anyTag (x : Choice) : allChoices.testBit (tag x) = true := by
  rw [allChoices,Nat.testBit_two_pow_sub_one,decide_eq_true (LC18Bypass.bound x)]

theorem exhaust (x : Choice) (bs : List ℕ) (h : Denials x bs)
    (check : union bs = allChoices) : False :=
  fuse bs h (by rw [check,anyTag])

theorem remain (x : Choice) (bs alive : List ℕ) (h : Denials x bs)
    (check : (List.range 73).all (fun i => (union bs).testBit i || alive.contains i) = true) :
    tag x ∈ alive := by
  have ht := List.all_eq_true.mp check _ (List.mem_range.mpr (LC18Bypass.bound x))
  rw [Bool.or_eq_true,List.contains_iff_mem] at ht
  exact ht.resolve_left (fuse bs h)

end LC18PivotSeal


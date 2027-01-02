module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCalls
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvHeld
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvLinkPut

/-!
# The merge's events in `segments::run` (x86-64): one event

From an event's read (`3070`) to the next event's head (`3064`) with the memory its replay gives, to the failure's exit
(`4339`), or to a stop of a callee:

- `putP_step`, `putB_all`, `putA_all`: a store from the cell's page's slot, its calls included;
- `evP_step` (`Put`), `evL_step` (`Link`); `evU_step` (`Unwritten`) is `EvUnw`'s;
- `ev_step`: any event.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event replay)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (EventAt)
open ProverX64V3Clmul.Execute.SegWalk (WordE)

public section

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {v : Event}
  {a b k : Nat} {w : E}

/-- A store to a linked cell is the word stored, then carried. -/
theorem EvPutOf.linked (h : EvPutOf F v m mo k w) (hl : (mo.cells k).state = .linked) :
    EvAll F fun sk ↦ replay sk m v = ((stored mo k w).spread k w).toOption :=
  fun s' gs w' gj a1 a2 ↦ (h s' gs w' gj a1 a2).trans (put_linked hl)

/-- **A `Put`'s store** from the cell's page's slot (`3120`). -/
theorem putP_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evPg 3120 .rax) [] (v :: l) m mo g st) (hk : k < 2 ^ 32) (hlt : k < mo.used)
    (hput : EvPutOf F v m mo k w) (hg : PgAt k g)
    (hcx : reg st.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 k) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 448) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 704) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  putCell_step hp hL hK h hlt hput hg hcx hbx w1 w2 hcur (kL _)
    (fun _ _ h1 hl hx1 q hcur1 ↦ putSpread_step C D hp hL hK h1 (hput.linked hl) hk hx1 q hcur1 hR kL kF)
    fun _ _ h1 _ hno hx1 q hcur1 ↦ putConflict_step C D hp hL hK h1 hno hlt hk hx1 q hcur1 hR kF

/-- **A link's store to its second cell** from the cell's page's slot (`3269`). -/
theorem putB_all [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evPg 3269 .rax) [] (v :: l) m mo g st) (hk : k < 2 ^ 32) (hlt : k < mo.used)
    (hput : EvPutOf F v m mo k w) (hg : PgAt k g)
    (hcx : reg st.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k))
    (hx : reg st.data .r12 = BitVec.ofNat 64 k) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  putB_step hp hL hK h hlt hput hg hcx hx w1 w2 hcur
    (fun _ _ h1 hax hcur1 ↦ linkOk_step hp hL h1 hax hcur1 (kL _))
    (fun _ _ h1 hl hx1 q hcur1 ↦ spreadB_step C D hp hL hK h1 (hput.linked hl) hk hx1 q hcur1 hR kL kF)
    fun _ _ h1 _ hno hx1 q hcur1 ↦ conflictB_step C D hp hL hK h1 hno hlt hk hx1 q hcur1 hR kF

/-- **A link's store to its first cell** from the cell's page's slot (`3334`). -/
theorem putA_all [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvM F (evPg 3334 .rax) [] (v :: l) m mo g st) (hk : k < 2 ^ 32) (hlt : k < mo.used)
    (hput : EvPutOf F v m mo k w) (hg : PgAt k g)
    (hcx : reg st.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k))
    (hx : reg st.data .rbx = BitVec.ofNat 64 k) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  putA_step hp hL hK h hlt hput hg hcx hx w1 w2 hcur
    (fun _ _ h1 hax hcur1 ↦ linkOk_step hp hL h1 hax hcur1 (kL _))
    (fun _ _ h1 hl hx1 q hcur1 ↦ spreadA_step C D hp hL hK h1 (hput.linked hl) hk hx1 q hcur1 hR kL kF)
    fun _ _ h1 _ hno hx1 q hcur1 ↦ conflictA_step C D hp hL hK h1 hno hlt hk hx1 q hcur1 hR kF

/-- **`Put a w`** from its read. -/
theorem evP_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvS F cEv (.put a w :: l) m g st) (hv : EventAt st.data.dmem (g 46) (.put a w))
    (hr : EvReg F.c (l.length + 1) (g 46) st.data) (h13 : reg st.data .r13 = g 46 + 8#64)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have put : EvSkip F a false → EvPutOf F (.put a w) m m a w := fun hs s' gs w' gj a1 a2 ↦
    replay_put (hs s' gs w' gj a1 a2)
  refine readP_step hp hL h hv hr h13 (kL m) (fun g1 st1 h1 hu ha hs hx w1 w2 hcur ↦ ?_)
    fun g1 st1 h1 hlt ha hs hg hx hcx w1 w2 hcur ↦ ?_
  · exact growP_step C hp hL hK h1 (put hs) ha hu hx w1 w2 hcur hR fun _ _ h2 hlt q hg hcx hx w1 w2 hcur ↦
      putP_step C D hp hL hK h2 ha hlt q hg hcx hx w1 w2 hcur hR kL kF
  · exact putP_step C D hp hL hK h1 ha hlt (put hs) hg hcx hx w1 w2 hcur hR kL kF

/-- **A link whose first cell is not written**, from the second one's page's slot (`3311`). -/
theorem linkB_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (h : EvS F (evPg 3311 .rcx) (.link a b :: l) m g st)
    (hna : ¬(a < m.used ∧ (m.cells a).state = .written)) (hbu : b < m.used) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (sa : EvSkip F a false) (sb : EvSkip F b false) (hg : PgAt b g)
    (hdx : reg st.data .rdx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 b)) (hk : EvLk m a b st.data)
    (hcur : EvCur F l.length st.data) {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine readB_step hp hL h hna hbu ha sa sb hg hdx hk hcur (fun g1 st1 h1 hrp hax hbx hcur1 ↦ ?_)
    (fun g1 st1 h1 hu hput hx w1 w2 hcur1 ↦ ?_) fun g1 st1 h1 hlt hput hg hcx hx w1 w2 hcur1 ↦ ?_
  · exact linkCall_step C hp hL hK h1 hrp ha hb hax hbx hcur1 hR (kL _)
  · exact growA_step C hp hL hK h1 hput ha hu hx w1 w2 hcur1 hR fun _ _ h2 hlt q hg hcx hx w1 w2 hcur ↦
      putA_all C D hp hL hK h2 ha hlt q hg hcx hx w1 w2 hcur hR kL kF
  · exact putA_all C D hp hL hK h1 ha hlt hput hg hcx hx w1 w2 hcur1 hR kL kF

/-- **`Link a b`** from its read. -/
theorem evL_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvS F cEv (.link a b :: l) m g st) (hv : EventAt st.data.dmem (g 46) (.link a b))
    (hr : EvReg F.c (l.length + 1) (g 46) st.data) (h13 : reg st.data .r13 = g 46 + 8#64)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine readL_step hp hL h hv hr h13 (fun g1 st1 h1 hua hub ha hb sa sb hax hbx hcur ↦ ?_)
    (fun g1 st1 h1 hua hbu ha hb sa sb hg hdx hk hcur ↦ ?_) (fun g1 st1 h1 hau ha hb sa sb hg hdx hk hcur ↦ ?_)
    (fun g1 st1 h1 hau ha hb hne hs hg hdx h8 hk hcur ↦ ?_) kF
  · -- both past `used`: linked
    refine linkCall_step C hp hL hK h1 (fun s' gs w' gj a1 a2 ↦ ?_) ha hb hax hbx hcur hR (kL _)
    refine (evAll_deref sa sb s' gs w' gj a1 a2).trans ?_
    rw [deref_link (fun q ↦ absurd q.1 (Nat.not_lt.mpr hua)) fun q ↦ absurd q.1 (Nat.not_lt.mpr hub)]
    rfl
  · -- the first past `used`
    exact linkB_step C D hp hL hK h1 (fun q ↦ absurd q.1 (Nat.not_lt.mpr hua)) hbu ha hb sa sb hg hdx hk hcur hR kL kF
  · -- the first below `used`
    refine readA_step hp hL h1 hau hb sa sb hg hdx hk hcur (fun g2 st2 h2 hrp hax hbx hcur2 ↦ ?_)
      (fun g2 st2 h2 hns hbu hg hdx hk hcur2 ↦ ?_) (fun g2 st2 h2 hu hput hx w1 w2 hcur2 ↦ ?_)
      fun g2 st2 h2 hlt hput hg hcx hx w1 w2 hcur2 ↦ ?_
    · exact linkCall_step C hp hL hK h2 hrp ha hb hax hbx hcur2 hR (kL _)
    · exact linkB_step C D hp hL hK h2 (fun q ↦ hns q.2) hbu ha hb sa sb hg hdx hk hcur2 hR kL kF
    · exact growB_step C hp hL hK h2 hput hb hu hx w1 w2 hcur2 hR fun _ _ h3 hlt q hg hcx hx w1 w2 hcur ↦
        putB_all C D hp hL hK h3 hb hlt q hg hcx hx w1 w2 hcur hR kL kF
    · exact putB_all C D hp hL hK h2 hb hlt hput hg hcx hx w1 w2 hcur2 hR kL kF
  · -- one cell in the next segment's first frame
    exact heldL_step hp hL h1 hau hb hne hs hg hdx h8 hk hcur (kL m) kF

/-- **One event** from its read (`3070`): the next event's head with the memory its replay gives, the failure's exit, or
a callee's stop. -/
theorem ev_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvS F cEv (v :: l) m g st) (hv : EventAt st.data.dmem (g 46) v)
    (hr : EvReg F.c (l.length + 1) (g 46) st.data) (h13 : reg st.data .r13 = g 46 + 8#64)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  match v with
  | .put _ _ => evP_step C D hp hL hK h hv hr h13 hR kL kF
  | .link _ _ => evL_step C D hp hL hK h hv hr h13 hR kL kF
  | .unwritten _ => evU_step hp hL h hv hr h13 (kL m) kF

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

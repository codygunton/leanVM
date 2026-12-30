module

public import ProverAsm.Layout.X64.Build.S4.ColdCall
public import ProverAsm.Layout.X64.Build.S4.Start
public import ProverAsm.Layout.X64.Build.ColdKept
public import ProverAsm.Layout.X64.Build.CutMoved
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Heavy

/-!
# The build's state after the fill that sets the pool up (x86-64)

The fill is called from a start with no pool and returns with one. Its postcondition compares with the state after the
setup (`Call.offTask`), and the loop goes on from the moved start (`WarmStartAt.moved`), whose arguments do not hold the
steps' lanes.

- `Restart`: that start, and where it comes from;
- `ColdIn.restart`: there is one, and the state after the setup is a later point from it (`PastL`);
- `ColdIn.block_same`: a byte of the witness's blocks off the fill's windows is after the fill as at its call;
- `ColdIn.sg_fill`: `S4`'s facts after the fill, from the moved start.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Witness.Columns
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.TableFill (poolObjs ColdFill PoolMade insert_get)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back
open LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **A start of the build with a pool, made from the start `m0` that had none**: the setup was called in the state `m`,
with the runtime at `σ`, the line `line` and the blocks `gone` of the start possibly gone; it returned in `me`, with the
runtime at `σ'`. The new start `m1` has `n` threads and the arguments without the steps' lanes. -/
structure Restart [Host] (rt : Runtime) (S Si : Nat) (σ0 : RtState) (tb : BitVec 64) (off : Nat) (prog : LeanIsaProgram)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) (n : Nat) (line0 : BitVec 64 × Nat)
    (m0 : MachineData) (gone : List (BitVec 64 × Nat)) (line : BitVec 64 × Nat) (σ σ' : RtState) (m me : MachineData)
    (p wp : BitVec 64) (d' : DataMem) : Prop where
  two : 2 ≤ n
  ok : GoneOk S σ0 a.freeLanes m0 line0 gone
  before : BeforeSetup rt S σ0 tb off gone line m0 σ m
  up : SetUp proveImage rt Si σ σ' tb off line n p wp m me
  moved : Moved σ0 tb off gone m0 me d'
  sub : ∀ q, scratchRet m Si q → scratchRet m0 S q
  start : WarmStart (weakRt rt σ'.tls σ'.thr) S (movedRt σ0 σ σ' gone (lineBlock line)) tb off prog img steps
    a.freeLanes n p wp (setUpScratches σ' off line) { m0 with dmem := d' }
  keeps : StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) gone a.freeLanes m0
    (movedRt σ0 σ σ' gone (lineBlock line)) n p wp (setUpScratches σ' off line) { m0 with dmem := d' }

end

public section

variable [Host] {rt : Runtime} {S Sf Si : Nat} {σ0 σ σ1 σ' : RtState} {tb : BitVec 64} {off n cd t : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
  {pool wp0 p wp : BitVec 64} {line0 : BitVec 64 × Nat} {m0 m me d d2 : MachineData} {Q : BitVec 64 × BitVec 64}
  {wins : Array Win} {bP : Bufs} {l : Nat → BitVec 64 × Nat} {ba : BufAddrs} {g g' : Nat → BitVec 64} {q : BitVec 64}
  {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {d' : DataMem}

/-- **`Along` in a memory that differs in `IN_TASK`**, whose byte is written there. -/
theorem Along.task {σn : RtState} {m1 e : MachineData} {v : UInt8} {it : BitVec 64} (A : Along rt S σn it m1 σ' me)
    (hr : RtAt rt σ' e.dmem) (he : e.dmem = me.dmem.insert it v) (hh : ¬ InHole it) : Along rt S σn it m1 σ' e where
  rt := hr
  own := A.own
  live := A.live
  new := A.new
  threads := A.threads
  hole q hq hu := by
    rw [he, insert_get.2 q fun (h : q = it) ↦ hh (h ▸ hq)]
    exact A.hole q hq hu
  kept q ho hm := by
    rw [he]
    by_cases h : q = it
    · rw [h, insert_get.1]; rfl
    · rw [insert_get.2 q h]; exact A.kept q ho hm
  fixed q hm ho h1 hf ht := by
    rw [he, insert_get.2 q fun (h : q = it) ↦ ht (h ▸ BarFix.self _)]
    exact A.fixed q hm ho h1 hf ht

/-- `PastL` is of the memory only. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.regs {cold : Option Nat} {T : Nat} {cell it : BitVec 64}
    {sc : Scratches} {A : BuildArgs} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop} {e : MachineData}
    (P : PastLAt cold rt S σ0 T pool wp cell sc A it m0 l fr Ex σ e) (h : d.dmem = e.dmem) :
    PastLAt cold rt S σ0 T pool wp cell sc A it m0 l fr Ex σ d := by
  have hd : d = { d with dmem := e.dmem } := by rw [← h]
  rw [hd]
  exact ⟨P.rt, P.live, P.own, P.lines, P.new, P.hole, P.kept, P.since, P.same, P.sub, P.tab⟩

/-- `IN_TASK` is not in the hole. -/
theorem ColdIn.task_hole (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) :
    ¬ InHole (tb + addrOf inTaskDtpoffLabel) := fun h ↦ by
  have hm := BarFix.mapped (C.start.image _ (Obj.region (tb := tb) (setupObj_in setup_sub_proveAll inTask_obj))).1
    (BarFix.self (tb + addrOf inTaskDtpoffLabel))
  rw [Option.isNone_iff_eq_none.mp (C.start.hole _ h)] at hm
  cases hm

/-- **The witness's blocks have bytes.** -/
theorem SG.pos {cold : Option Nat} {T : Nat} {cell : BitVec 64} {sc : Scratches} {A : BuildArgs}
    {fr : List (BitVec 64 × Nat)} (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc A m0)
    (hmem : 0 < A.mem.len) (H : SG cold Q rt S σ0 T pool wp cell sc A cd tb m0 t fr wins bP l ba σ g d) :
    ∀ x ∈ blocksE g ba bP, 0 < x.2 := by
  obtain ⟨b0, h1, h2⟩ := H.link.ex
  have hs := (place_same (split_same h1) h2).1
  have h3 := H.link.states
  have h4 := (split_win h1 5).2
  have h5 : (bufs0 (g 94).toNat (stepsOf A)).q.size = (g 94).toNat := Array.size_replicate ..
  have h6 := Nat.two_pow_pos (A.stackLayout.taus.getD opKeccak 0)
  have h7 : 0 < stepsOf A := h6
  have h8 : qkeccakSlots = 50 := qkeccakSlots_eq
  rw [h5] at h4
  refine blocks_pos h hmem H.base.base ?_ hs
  have h9 : (bufs0 (g 94).toNat (stepsOf A)).q.size = bP.q.size := (hs.1 .stack).symm
  rw [← h9, h5]
  have : 50 * stepsOf A ≤ (wins.getD 5 Win.empty).len := by rw [← h8]; exact h3
  omega

/-- **The KECCAK table has 512 rows or more.** -/
theorem SG.steps_ge {cold : Option Nat} {T : Nat} {cell : BitVec 64} {sc : Scratches} {A : BuildArgs}
    {fr : List (BitVec 64 × Nat)} (H : SG cold Q rt S σ0 T pool wp cell sc A cd tb m0 t fr wins bP l ba σ g d) :
    512 ≤ stepsOf A := by
  obtain ⟨b0, h1, h2⟩ := H.link.ex
  have h3 : qkeccakSlots * stepsOf A = qkeccakSlots * 2 ^ nStepsLog A.trace.keccak.size :=
    (place_same (split_same h1) h2).2.2
  rw [Nat.eq_of_mul_eq_mul_left (by rw [qkeccakSlots_eq]; decide) h3]
  have h9 : 9 ≤ nStepsLog A.trace.keccak.size := by
    rw [nStepsLog_eq, keccakMinStepsLog_eq]
    exact Nat.le_max_right _ _
  exact Nat.pow_le_pow_right (n := 2) (by decide) h9

section
variable (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0)
  (V : Restart rt S Si σ0 tb off prog img steps a n line0 m0 (lineBlock line0 :: freed1 a) (l 0) σ1 σ' m me p wp d')
include C V

/-- **The frame and the caller's bytes are the same at the moved start.** -/
theorem ColdIn.caller_same (hq : InRegions (frameRegion S m0 :: callerRegions a.freeLanes m0) q) :
    d'.get? q = m0.dmem.get? q :=
  V.moved.same_firm V.before (C.start.freeLanes.firm V.ok C.reads hq)

theorem ColdIn.pub_moved : pubW { m0 with dmem := d' } = pubW m0 := by
  refine congrArg (BitVec.ofNat 64) (ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_)
  show d'.get? (rspOf m0 + 472#64 + _) = m0.dmem.get? (rspOf m0 + 472#64 + _)
  rw [show (472#64 : BitVec 64) = BitVec.ofNat 64 472 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact C.caller_same V ⟨_, List.mem_cons_self, C.start.frame_of_rsp (inR _ (by omega))⟩

theorem ColdIn.prog_moved : progB { m0 with dmem := d' } = progB m0 := by
  refine congrArg (BitVec.ofNat 64) (ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_)
  refine C.caller_same V ⟨(proveBuildLoc.program m0, 24), List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_left _ (by simp [buildReads]))), ?_⟩
  show InRange (proveBuildLoc.program m0) 24 (proveBuildLoc.program m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact inR _ (by omega)

end

section
variable (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hSf : Sf + 8 ≤ S) (ht : t < 6)
  (H : SG (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb
    m0 t (freed1 a) wins bP l ba σ g d)
  (G : FillRegs tb (onFoot a m0) m0 (winsB (onFoot a m0) wins) t g d)
  (M : PoolMade (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line0)
    (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d) n Si Pl σ1 σ' p wp m me)

include C hSf ht H G M in
/-- **The start with the pool that a fill made.** -/
theorem ColdIn.restart (hPl : ∀ σ' line T p wp d, Pl σ' line T p wp d →
      PoolPlaced σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) d) :
    ∃ d', Restart rt S Si σ0 tb off prog img steps a n line0 m0 (lineBlock line0 :: freed1 a) (l 0) σ1 σ' m me p wp
      d' := by
  obtain ⟨d', V⟩ := exists_moved σ0 tb off (lineBlock line0 :: freed1 a) m0 me
  have hG := C.start.gone_freed
  have B := C.before hSf ht H G M
  have hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q := fun q hq ↦
    Fragment.callee_scratchRet C.start.runtime.1 hSf G.rsp (M.sub q hq)
  obtain ⟨W, K⟩ := C.start.freeLanes.moved hG C.link C.reads B M.up (hPl _ _ _ _ _ _ M.place) V M.two hsi
  exact ⟨d', M.two, hG, B, M.up, V, hsi, W, K⟩

variable (V : Restart rt S Si σ0 tb off prog img steps a n line0 m0 (lineBlock line0 :: freed1 a) (l 0) σ1 σ' m me p wp
  d')

include C M V in
/-- **The state after the setup is a later point of the build from the moved start.** `e` has the memory after the
setup, with `IN_TASK` clear. -/
theorem ColdIn.past {e : MachineData} (he : e.dmem = me.dmem.insert (tb + addrOf inTaskDtpoffLabel) 0) :
    PastL rt S (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) n p wp
      (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off (l 0)) (onFoot a.freeLanes { m0 with dmem := d' })
      (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' } (setUpScratches σ' off (l 0)).lines [] (fun _ ↦ False) σ'
      e := by
  have r := M.entry.rtPre
  have hr : RtAt rt σ' e.dmem := by
    rw [he]
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.2.1⟩
  exact ((Along.task (V.moved.along V.before V.up V.sub) hr he C.task_hole).past V.start.buildPre).toL V.start.buildPre

include M V in
/-- **A block of the build's own at the fill's call** is one that it got after the moved start. -/
theorem fresh_moved {x : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 x d) (hl : x ≠ lineBlock (l 0)) :
    FreshK (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) σ' { m0 with dmem := d' } x me ∧
      x ∈ σ1.live := by
  have hx : x ∈ σ1.live := (M.now.live x).2 hf.1
  exact ⟨Moved.fresh V.up (d := d) ⟨hx, hf.2.1, hf.2.2⟩ hl, hx⟩

include C M V in
/-- **A byte of such a block that the fill does not write** has after the setup the value of the call. -/
theorem ColdIn.setup_same {x : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 x d) (hl : x ≠ lineBlock (l 0))
    (hq : InRange x.1 x.2 q) (hu : (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
      (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).Usable q)
    (hw : ¬ InRegions (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
      (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).ws q) :
    me.dmem.get? q = d.dmem.get? q := by
  have F := C.start
  have hm0 : ∀ q, scratchRet m0 S q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧
      ¬ InRegions (lineBlock line0 :: freed1 a) q := fun q hq ↦ by
    have hS := F.runtime.1.1
    have f := F.freeLanes.firm V.ok C.reads (q := q) ⟨_, List.mem_cons_self, F.in_frame.mpr (by
      have h1 := F.runtime.1.2.1
      have hx : InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 8) q := hq
      rw [NativeRustcX64.Sym.inRange_iff (by rw [Fragment.sub_toNat hS]; omega), Fragment.sub_toNat hS] at hx
      omega)⟩
    exact ⟨f.mapped, f.own, f.gone⟩
  have K := fresh_moved M V hf hl
  exact (Moved.fresh_same V.before V.up V.sub hm0 K.2 hf.2.1 hq).trans (M.now.same hu hw)

include C hSf ht H G M V in
/-- **A byte of the witness's blocks off the fill's windows** is after the fill as at its call. -/
theorem ColdIn.block_same (hQ : TableFill.FillPost ((callOf (some n) rt Sf σ 1 pool wp0
      (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g
      d).warm n σ' p wp ((callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
      (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).offTask me)) d2)
    {x : BitVec 64 × Nat} (hx : x ∈ blocksE g ba bP) (hq : InRange x.1 x.2 q)
    (hw : ∀ i < tableWidths.getD t 0, ¬ WinQ ba (tableWin (winsB (onFoot a m0) wins) t i) q) :
    d2.dmem.get? q = d.dmem.get? q := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  have h0 : 0 < x.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hf := H.bufs.fresh x (by rw [blocks_fills]; exact hx) h0
  have hl := H.line x hx 0 Nat.one_pos
  obtain ⟨hj, ho⟩ := H.job h hS8 hx hq
  have hn := loose_nf h hS8 (looseF_own (T := 1) (sc := coldScratch tb off line0) (fr := (onFoot a m0).taken) ho)
  have hws : ¬ InRegions (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
      (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).ws q := fun hx ↦
    not_ws h hw hn.1 hn.2 (ws_cls ht H.bufs.wins (d := d) (g := g) (by rw [← G.rsi]; exact hx))
  have hu := (hj.usable h hSf H.past G.rsp (kind := kindOf t) (fa := fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g
    d.dmem)).1
  obtain ⟨K, -⟩ := fresh_moved M V hf hl
  -- the byte at the state after the setup
  have P1 := (C.past M V (e := (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
    (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).offTask me) rfl).regs
    (d := { d with dmem := me.dmem.insert (tb + addrOf inTaskDtpoffLabel) 0 }) rfl
  have hN := V.start.buildPre
  have hne : ∀ i < n, x ≠ lineBlock ((setUpScratches σ' off (l 0)).lines i) := fun i _ he ↦ by
    by_cases hi : i = 0
    · subst hi; exact hl he
    · exact lines_empty (σ' := σ') (off := off) (line := l 0) hi (Nat.pos_of_ne_zero fun hz ↦ by
        rw [he] at h0; simp [lineBlock, hz] at h0)
  have hown : LooseF (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) n
      (setUpScratches σ' off (l 0)) [] { m0 with dmem := d' } q := by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact looseF_own (K.2.2.2.2 i hi)
  have hj' := JobByte.fresh hN P1 K.1 hne hq hown
  have hu' := (hj'.usable hN hSf P1 G.rsp (kind := kindOf t) (fa := fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g
    d.dmem)).1
  refine (TableFill.FillPost.same hQ hu' hws).trans ?_
  refine (insert_get.2 q fun he ↦ hn.2 (he ▸ BarFix.self _)).trans ?_
  exact C.setup_same M V hf hl hq hu hws

include C hSf ht H G M V in
/-- **S4's facts after the fill that set the pool up**, from the moved start. -/
theorem ColdIn.sg_fill (R : RowS σ0 1 (coldScratch tb off line0) m0 t (freed1 a) l ba bP σ g d)
    (hQ : TableFill.FillPost ((callOf (some n) rt Sf σ 1 pool wp0
      (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g
      d).warm n σ' p wp ((callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
      (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).offTask me)) d2)
    (hmem : 0 < a.mem.len) (hdf : d2.df = d.df) (he : ∀ j < 226, g' j = g j)
    (h226 : g' 226 = BitVec.ofNat 64 (kindOf t).nCommittedColumns) :
    PS4 none Q rt S (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) n p wp
      (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off (l 0)) (onFoot a.freeLanes { m0 with dmem := d' }) cd tb
      { m0 with dmem := d' } (t + 1) []
      (DoneS (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) n (setUpScratches σ' off (l 0))
        { m0 with dmem := d' } t []) g' d2 := by
  have h := C.start.buildPre
  have hN := V.start.buildPre
  have P1 := (C.past M V (e := (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
    (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g d).offTask me) rfl).regs
    (d := { d with dmem := me.dmem.insert (tb + addrOf inTaskDtpoffLabel) 0 }) rfl
  have K : ∀ {x}, x ∈ blocksE g ba bP → 0 < x.2 → FreshK (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a)
      (lineBlock (l 0))) σ' { m0 with dmem := d' } x me := fun {x} hx h0 ↦
    (fresh_moved M V (H.bufs.fresh x (by rw [blocks_fills]; exact hx) h0) (H.line x hx 0 Nat.one_pos)).1
  have hne : ∀ {x : BitVec 64 × Nat}, 0 < x.2 → x ≠ lineBlock (l 0) → ∀ i < n,
      x ≠ lineBlock ((setUpScratches σ' off (l 0)).lines i) := fun {x} h0 hl i _ he ↦ by
    by_cases hi : i = 0
    · subst hi; exact hl he
    · exact lines_empty (σ' := σ') (off := off) (line := l 0) hi (Nat.pos_of_ne_zero fun hz ↦ by
        rw [he] at h0; simp [lineBlock, hz] at h0)
  obtain ⟨σ2, P2, hlive⟩ := fill_past hN hSf P1 G.rsp (kind := kindOf t)
    (fa := fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g d.dmem) (fun q hq ↦ by
      rcases hq with hq | hq
      · obtain ⟨i, hw⟩ := region_win H hq
        obtain ⟨x, hx, hin⟩ := H.win hw
        obtain ⟨j, hj, rfl⟩ := inRange_eq hin
        exact .inl (looseF_own ((K (blocks_mem (g := g) hx) (by omega)).2.2.2.2 j hj))
      · have hq : InRange (ProverAsm.Statement.Commit.off (reg d .rsi) 96) 8 q := hq
        rw [G.rsi] at hq
        obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        rw [ProverAsm.Statement.Commit.off, add_ofNat_add]
        exact .inr (h.frame.inFrag_iff.2 (by
          have := (frame_iff h).1 (ctx_frame h (i := 96 + j) (by omega)); omega))) hQ
  have up : ∀ b ∈ σ.live, b ∈ σ2.live := fun b hb ↦ (hlive b).2 (M.up.kept.live b ((M.now.live b).2 hb))
  obtain ⟨-, -, -, -, -, -, -, -, hcols, -⟩ := id hQ
  obtain ⟨c1, ⟨c2, c3, c4, c5⟩, c6, c7, c8, c9, c10⟩ := sg_core h ht H R (fill_entry h hSf ht H R G) hcols
    (fun x hx q hq hw ↦ C.block_same hSf ht H G M V hQ hx hq hw) P2.rt.1.2.1 up hdf he h226
  have hpos : 0 < rowBytes t := (M.now.rt.2.1.2.2 _ ((M.now.live _).2 R.own.live)).2.2.2.2.1
  have hsince : SinceStart σ0 σ1 (lineBlock line0 :: freed1 a) (lineBlock (l 0)) (g 224, rowBytes t) :=
    ⟨(M.now.live _).2 R.own.live, fun h0 ↦ by
      by_cases hs : (g 224, rowBytes t) ∈ (coldScratch tb off line0).blocks 1
      · obtain ⟨i, -, he⟩ := List.mem_map.1 hs
        exact he ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (R.own.new h0 hs), R.own.line 0 Nat.one_pos⟩
  have hprog := C.prog_moved V
  refine ⟨wins, bP, (setUpScratches σ' off (l 0)).lines, ba, σ2, ⟨⟨⟨pb_moved C.start.freeLanes V.ok C.reads V.before
      V.moved c1.base, c1.tls, c1.counts, c1.con0, c1.con1, c1.steps, c1.log, c1.qlen, c1.gpow, c1.mlog, c1.addrs⟩,
      c1.pub.trans (C.pub_moved V).symm⟩, c2, c3, c4, ⟨c5.ex, c5.size, c5.states⟩, P2, fun x hx i hi ↦ ?_,
      ⟨c6.q, c6.words, c6.inputs, fun x hx h0 ↦ ?_, c6.apart, c6.wins, c6.bufs⟩⟩, c8.trans hprog.symm, c9, ?_⟩
  · have hx' := (c7 x).1 hx
    exact hne (H.pos h hmem x hx') (H.line x hx' 0 Nat.one_pos) i hi
  · have f := c6.fresh x hx h0
    have k := K ((c7 x).1 (by rw [blocks_fills] at hx; exact hx)) h0
    exact ⟨f.1, k.2.1, f.2.2.1, f.2.2.2.1, k.2.2.2.2⟩
  · rw [c10]
    refine ⟨up _ R.own.live, fun hx ↦ absurd hsince (mem_movedRt.mp hx).2, fun q hq ↦ looseF_own (.inl (.inr ⟨_, hsince,
      hq⟩)), hne hpos (R.own.line 0 Nat.one_pos), fun hx ↦ R.own.off ((c7 _).1 hx)⟩

end

end

end ProverAsm.Layout.X64.Build.S4

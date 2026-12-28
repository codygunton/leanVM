module

public import Bridge.Elf.X64.BinaryBridge
public import Bridge.ProverAsm.Statement.Whir.X64
public import ProverAsm.Commit.X64.StandardFrob
public import ProverX64V3Clmul.Execute.Links.MemBody
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Link

/-!
# Memory's links in `segments::run`'s merge (x86-64), as `Mem::link` holds them

The merge inserts into memory's links itself (`m.links.entry(k).or_default().extend(v)`), as `Mem::link`
does. `Mem::link`'s proof (`Links.MemBody`) is about a run on the links' blocks (`Links.LStep`) in a frame of
72 bytes; here that frame is the 8 bytes of a call's return address and the first 64 of the body's:

- `linkL`: that run's fixed part;
- `links_open`: at a cut of the merge the links are held (`Links.LH`);
- `links_close`: a run on the links' blocks that leaves no empty entry leaves what a call on the `Mem` with
  the new links leaves (`MemBack`);
- `kitImage_of`: `KitImage` for a kit whose shared reads are the call's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.Swap

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.Links (LCtx MCtx MB LH LStep LinkG lb gBlocks segT linksOf memA)

open ProverX64V3Clmul.KeccakGkr (scratchRet_iff scratch_iff)

@[expose] public section

section

variable [Kraken.Labels]

/-- **The run's fixed part**: the callees' stack below `R - 8`, `self` the `Mem`. -/
def linkL (c : Ctx) : LCtx := ⟨c.rt, c.S + walkFrame, c.R - 8#64, c.ma, memA⟩

/-- The 8 bytes at `a` as a register. -/
def regWord (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-- **The machine `Mem::link`'s body would run from**, its frame the body's first 64 bytes: the registers it
saves hold the words that are there. -/
def linkM (c : Ctx) (d : DataMem) : MachineData :=
  { c.m0 with
    dmem := d
    df := false
    regs := {
      rsp := .ofBitVec (c.R + 56#64)
      rdi := .ofBitVec (c.ma)
      rbx := .ofBitVec (regWord d (c.R + 8#64))
      r12 := .ofBitVec (regWord d (c.R + 16#64))
      r13 := .ofBitVec (regWord d (c.R + 24#64))
      r14 := .ofBitVec (regWord d (c.R + 32#64))
      r15 := .ofBitVec (regWord d (c.R + 40#64))
      rbp := .ofBitVec (regWord d (c.R + 48#64)) } }

/-- The run as `Mem::link`'s body's. -/
def linkC (c : Ctx) (σ : RtState) (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (d : DataMem) :
    MCtx := ⟨c.rt, c.S + walkFrame, σ, hm, x, tb, linkM c d⟩

end

end

public section

section

variable [Kraken.Labels]

theorem linkC_F (c : Ctx) (σ : RtState) (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr)
    (d : DataMem) : (linkC c σ hm x tb d).F = c.R - 8#64 := by
  show c.R + 56#64 - BitVec.ofNat 64 64 = c.R - 8#64
  bv_omega

theorem linkC_lctx (c : Ctx) (σ : RtState) (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr)
    (d : DataMem) : (linkC c σ hm x tb d).lctx memA = linkL c :=
  congrArg (fun F ↦ (⟨c.rt, c.S + walkFrame, F, c.ma, memA⟩ : LCtx)) (linkC_F c σ hm x tb d)

end

variable [Host] {c : Ctx} {σ σ' : RtState} {hm : MemHdrs} {x : Mem GPow} {tb : Option GPowHdr}
  {rest : List Region} {d : DataMem}

/-- The machine's RSP, `2384` below the entry's. -/
theorem linkM_rsp (c : Ctx) (d : DataMem) :
    rspOf (linkM c d) = rspOf c.m0 - BitVec.ofNat 64 2384 := by
  show rspOf c.m0 - 2440#64 + 56#64 = rspOf c.m0 - BitVec.ofNat 64 2384
  bv_omega

omit [Host] in
/-- A callee's stack, `k` bytes down a stack of `S0`, is in it. -/
theorem scratch_up {m m0 : MachineData} {S S0 k : Nat} (hr : (rspOf m).toNat = (rspOf m0).toNat - k)
    (hS : S + k = S0) (hle : S0 ≤ (rspOf m0).toNat) {p : BitVec 64} (h : scratch m S p) :
    scratch m0 S0 p := by
  rw [scratch_iff (by omega)] at h ⊢
  omega

omit [Host] in
/-- `scratch_up` with the return address. -/
theorem scratchRet_up {m m0 : MachineData} {S S0 k : Nat}
    (hr : (rspOf m).toNat = (rspOf m0).toNat - k) (hS : S + k = S0) (hle : S0 ≤ (rspOf m0).toNat)
    (ht : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {p : BitVec 64} (h : scratchRet m S p) :
    scratchRet m0 S0 p := by
  rw [scratchRet_iff (by omega) (by omega)] at h ⊢
  omega

/-- **`Mem::link`'s precondition there.** `hes`: the links' static empty group is off the stack. -/
theorem linkPre (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (henv : RunEnv c σ tb d)
    (hM : MemHeld σ d c.ma hm x tb)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
      (c.S + segRunFrame + 8)) : (linkC c σ hm x tb d).Pre := by
  have hS : c.S + segRunFrame = c.S + walkFrame + 64 + 2384 := by rw [segRunFrame_eq]; omega
  have hstack : ∀ r ∈ memRegions c.ma hm x, Apart r.1 r.2
      (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hso.objsOff _ (by simp [objRegions])
    · exact hso.stackLive r (hM.live r hr).1
  have U : MemCallPre0 c.rt (c.S + segRunFrame) σ c.ma hm x tb { c.virt d with df := false } := {
    full := hM.full.full0
    rt := hso.rtPre
    df := rfl
    consts := henv.consts.1
    vtable := ⟨henv.consts.2.1, henv.consts.2.2.1⟩
    tableOff := henv.table.2
    stack := hstack
    emptyStack := hes
    mapped := hM.mapped
    live := hM.live
    table := hM.table
    disj := hM.disj
    notOwned := hM.notOwned
    got := hM.got
    offTable := hM.offTable
    constsOff := hM.consts
    vtableOff := hM.vtable
    pos := hM.pos
    liveOff := hM.liveOff
    empty := hM.empty }
  rw [hS] at U
  have D : MemCallPre0 c.rt (c.S + walkFrame + 64) σ c.ma hm x tb (linkM c d) :=
    U.descend (linkM_rsp c d) rfl (fun _ h ↦ h) fun _ _ ↦ rfl
  obtain ⟨-, -, hR, hle, htop⟩ := hso.toNats
  have h64 : 2384 + 8 ≤ (rspOf c.m0).toNat := by omega
  refine ⟨{
    rt := D.rt
    df := rfl
    align := by
      have h3 := hL.align
      show (rspOf (linkM c d)).toNat % 16 = 8
      rw [linkM_rsp, toNat_sub_ofNat (by omega)]
      omega
    held := hM
    consts := D.consts
    vtable := D.vtable
    constsOff := henv.consts.2.2.2
    tableOff := D.tableOff
    vtableTable := fun r hr ↦ henv.constsTable r (by
      rw [List.mem_singleton.mp hr]
      simp [constRegs])
    stack := D.stack
    emptyStack := D.emptyStack }, henv.wconsts.2.2.2.2.2,
    fun r hr ↦ henv.roTable r (E4.Deref.Modes.memLinkPools_mem r hr), fun r hr ↦ ?_⟩
  have hq := E4.Deref.Modes.memLinkPools_mem r hr
  have hA := henv.ro r hq
  have hro : ∀ q, InRange r.1 r.2 q → RoByte c q := fun q hin ↦
    .inl ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hq))), hin⟩
  refine ⟨⟨hA.2.1, ?_, hA.2.2.2⟩, fun b hb ↦ ?_⟩
  · have h : Apart r.1 r.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) :=
      apart_of_inRange (roData_pos r hq) (Nat.succ_pos _) fun q h1 h2 ↦
        (hso.ro_quiet (hro q h1)).2.2.1 h2
    rw [hS] at h
    show Apart r.1 r.2 (rspOf (linkM c d) - BitVec.ofNat 64 (c.S + walkFrame + 64)) _
    rw [linkM_rsp]
    exact SegWalk.apart_lower (by omega) h
  · refine apart_of_inRange (roData_pos r hq) ?_ fun q h1 h2 ↦
      (hso.ro_quiet (hro q h1)).2.2.2 (.inr ⟨b, ?_, h2⟩)
    all_goals replace hb : b ∈ memRegions c.ma hm x := hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · show 0 < memBytes
        decide
      · exact hM.pos b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_append_left _ (by simp [objRegions])
      · exact List.mem_append_right _ (List.mem_append_left _ hb)

omit [Host] in
/-- A word of mapped memory. -/
theorem regWord_at {a : BitVec 64} (h : Mapped d a 8) : WordAt d a 8 (regWord d a).toNat :=
  ⟨h, by
    rw [regWord, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (show wordOf d a 8 < 2 ^ 64 from E1.wordOf_lt d a 8)).symm⟩

/-- **`Mem::link`'s body at the cut.** -/
theorem linkMB (P : (linkC c σ hm x tb d).Pre) : MB (linkC c σ hm x tb d) σ hm x d := by
  have O := P.on
  have hnw := O.noWrap
  have hWm : ∀ {p}, (linkC c σ hm x tb d).Wm p → InRange c.ma memBytes p := fun hp ↦ by
    rcases hp with hp | hp
    · exact Links.inRange_mono hp (show 728 ≤ memBytes by decide)
    · exact SegWalk.inRange_of_off (o := 736) hnw (by unfold memBytes; omega) hp
  have R1 : SwapRun c.rt (c.S + walkFrame + 64) σ σ c.ma hm x (fun _ ↦ False) (hm.blocks x)
      (hm.blocks x) [] (linkM c d) (linkM c d) :=
    SwapRun.writes (m := linkM c d) (m' := linkM c d) O (by rw [List.append_nil]) (fun _ h ↦ h)
      (fun _ _ ↦ rfl) ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩ rfl
  refine ⟨{
    df := R1.df
    rt := ⟨R1.rt.1, R1.rt.2.1, R1.rt.2.2.1, fun p hp ↦ R1.rt.2.2.2.1 p fun h ↦ hp (h.imp_right
      (Or.imp_right (Or.imp_left fun h ↦ h.elim False.elim .inr))), fun p hp ↦
      (R1.rt.2.2.2.2.1 p hp).imp_right (Or.imp_right fun h ↦ h.elim False.elim .inr),
      R1.rt.2.2.2.2.2⟩
    wm := fun _ hp ↦ hWm hp
    site := fun i hi hp ↦ by
      rcases hp with hp | hp
      · refine struct_not_in (i := i) (o := 0) (k := 728) hnw (by unfold memBytes; omega) (by decide)
          (.inr (by omega)) ?_
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact struct_not_in (i := i) (o := 736) (k := 8) hnw (by unfold memBytes; omega) (by decide)
          (by omega) hp
    wmOwn := fun _ hp ↦ (O.region_ok List.mem_cons_self (hWm hp)).1
    perm := R1.perm
    swap := R1.swap
    src := R1.src
    pos := R1.pos
    apart := R1.apart }, O, fun h0 ↦ ⟨h0, rfl⟩, fun y hy ↦ ?_, fun _ _ ↦ rfl⟩
  have sl : ∀ o, o + 8 ≤ 72 → Mapped d ((linkC c σ hm x tb d).F + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    have h := P.frame_stack (i := o + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) ho)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverX64V3Clmul.KeccakGkr.stackOk_mapped P.call.rt.1 h
  have e : ∀ o o' : Nat, BitVec.ofNat 64 o' = BitVec.ofNat 64 o + 8#64 →
      (linkC c σ hm x tb d).F + BitVec.ofNat 64 o' = c.R + BitVec.ofNat 64 o := fun o o' h ↦ by
    rw [linkC_F, h, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have w : ∀ o o' : Nat, o' + 8 ≤ 72 → BitVec.ofNat 64 o' = BitVec.ofNat 64 o + 8#64 →
      WordAt d ((linkC c σ hm x tb d).F + BitVec.ofNat 64 o') 8
        (regWord d (c.R + BitVec.ofNat 64 o)).toNat := fun o o' h1 h2 ↦ by
    have := sl o' h1
    rw [e o o' h2] at this ⊢
    exact regWord_at this
  simp only [MCtx.saved, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact w 8 16 (by decide) rfl
  · exact w 16 24 (by decide) rfl
  · exact w 24 32 (by decide) rfl
  · exact w 32 40 (by decide) rfl
  · exact w 40 48 (by decide) rfl
  · exact w 48 56 (by decide) rfl

/-- **Memory's links at a cut**: held (`LH`), the run's regions apart (`Geo`). -/
theorem links_open (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (henv : RunEnv c σ tb d)
    (hM : MemHeld σ d c.ma hm x tb)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
      (c.S + segRunFrame + 8)) :
    (linkL c).Geo ∧ ∃ g mp lvh, LH (linkL c) σ d hm.ctrl g mp lvh ∧ segT g = hm.t ∧
      linksOf mp = x.links ∧ hm.lv = gBlocks g lvh := by
  have P := linkPre hL hso henv hM hes
  have h1 := P.geo (L := memA) rfl (by decide) rfl
  have h2 := (linkMB P).links P (L := memA) rfl rfl rfl
  rw [linkC_lctx] at h1 h2
  exact ⟨h1, h2⟩

/-- **A run on the links' blocks that leaves no empty entry is one on the `Mem`** with the new links, each
below `used` (`hlt`): what a call on the `Mem` leaves. -/
theorem links_close (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d)
    (henv : RunEnv c σ tb d) (hM : MemHeld σ d c.ma hm x tb)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
      (c.S + segRunFrame + 8)) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hrest : ∀ b ∈ rest, b ∉ hm.blocks x) {g g' : LinkG} {mp mp' : UInt32 → Option (List Nat)}
    {lvh lvh' : Nat → VecHdr} {ctrl' : BitVec 64} {m m' : MachineData} (hd : m.dmem = d)
    (H0 : LH (linkL c) σ d hm.ctrl g mp lvh) (hg : segT g = hm.t) (hlv : hm.lv = gBlocks g lvh)
    (hs : LStep (linkL c) σ (lb hm.ctrl g lvh) σ' (lb ctrl' g' lvh') m m')
    (H1 : LH (linkL c) σ' m'.dmem ctrl' g' mp' lvh') (hne : ∀ i ≤ g'.mask, g'.Full i → g'.val i ≠ [])
    (hm' : g'.mask ≠ 0) (hlt : ∀ k, ∀ q ∈ linksOf mp' k, q < x.used) :
    ∃ σ2 hm2 tb2, MemBack c σ σ2 hm hm2 x { x with links := linksOf mp' } tb tb2 rest d m'.dmem := by
  subst hd
  have P := linkPre hL hso henv hM hes
  have B := linkMB P
  have hlb : ∀ b ∈ lb hm.ctrl g lvh, b ∈ hm.blocks x := fun b hb ↦ by
    have hmask : g.mask = hm.t.mask := by rw [← hg]; rfl
    rw [lb, hmask, ← hlv] at hb
    exact (Links.blocks_lb hm x).mem_iff.2 (List.mem_append_left _ hb)
  have hnw := P.on.noWrap
  have hq : ∀ p, MemQuiet c σ tb hm x m.dmem p → m'.dmem.get? p = m.dmem.get? p := by
    rintro p ⟨⟨h1, h2⟩, h3, h4, -⟩
    refine hs.get ⟨h2, h1, fun ⟨b, hb, hin⟩ ↦ h4 ⟨b, List.mem_cons_of_mem _ (hlb b hb), hin⟩⟩ ?_
    rintro (h | h)
    · exact h3 (c.callStk_of_scratchRet
        (m := { c.m0 with regs := { rsp := .ofBitVec (c.R - 8#64) } }) rfl h)
    · exact h4 ⟨_, List.mem_cons_self,
        SegWalk.inRange_of_off (o := 696) (k := 32) hnw (show 696 + 32 ≤ memBytes by decide) h⟩
  have hhole : HoleKept (linkM c m.dmem) ((linkC c σ hm x tb m.dmem).up m'.dmem) := fun p h1 h2 ↦
    hs.hole p h1 h2
  have B' := B.push P (L := memA) rfl rfl (σ2 := σ') (g := g) (g' := g') (mp := mp) (mp' := mp')
    (lvh := lvh) (lvh' := lvh') (ctrl' := ctrl') (m := m) (m' := m') rfl
    (by rw [linkC_lctx]; exact H0) hg hlv (by rw [linkC_lctx]; exact hs)
    (by rw [linkC_lctx]; exact H1) hne hm'
  have hpost := B'.run.post P.on B'.on rfl hlt B'.emp (ret := fun _ _ ↦ True) trivial
  obtain ⟨-, -, hR, hle, htop⟩ := hso.toNats
  have hS : c.S + walkFrame + 64 + 2384 = c.S + segRunFrame := by rw [segRunFrame_eq]; omega
  have hrsp : (rspOf (linkM c m.dmem)).toNat = (rspOf c.m0).toNat - 2384 := by
    rw [linkM_rsp, toNat_sub_ofNat (by omega)]
  have htop' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := htop
  obtain ⟨-, σ2, hm2, tb2, hB, -⟩ := memBack_of (m := linkM c m.dmem)
    (m' := (linkC c σ hm x tb m.dmem).up m'.dmem) (n := c.S + walkFrame + 64)
    (x' := { x with links := linksOf mp' }) hL hso
    (fun _ ↦ scratchRet_up hrsp hS hle htop') (fun _ ↦ scratch_up hrsp hS hle)
        (fun p h _ ↦ hq p h) htb0 hrest hpost hhole
  exact ⟨σ2, hm2, tb2, hB⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

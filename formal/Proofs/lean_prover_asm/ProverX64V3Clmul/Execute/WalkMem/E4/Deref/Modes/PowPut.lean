module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowNote
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellRead
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Pc` and `Fp` past the note, and `PowOk`

- `On.putA2Match`: the put's cut (`5074`, `5143`; `sPutA2`), R13 the cell `a2`.
- `pow_put`: the put of `g^K` in `a2` from that cut (`put_run` with `powKind`).
- `pow_tail`: from `g^K` again (`5053`, `5122`; `sPowB`): `g^K` spilled at `1024(%rsp)` and
  `112(%rsp)`, `a2` covered (`Mem::grow`, `6836`, `6842`), then `pow_put`.
- `pow_ok`: `PowOk` from the callees' contracts: `pow_start`, `note_step`, `pow_tail`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (Mem derefMode maxCells)
open ProverAsm.Model.Hints (GPow maxIndex)
open LeanVM.Parameters (E K ofK)

public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m m' : MachineData} {o1 a2 a3 : Nat}

/-- **At the put of `a2`** (`sPutA2`), R13 the cell `a` below `used`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.putA2Match (h : On c s L m) {a : Nat}
    (hlt : a < s.mem.used) (ha : a < 2 ^ 32) (hr : reg m .r13 = BitVec.ofNat 64 a) :
    Match (c.env m (E3.cellEx s.hm a) [5] 0) sPutA2 m := by
  have E := h.cellEnv hlt 0
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hb0 : (c.env m (E3.cellEx s.hm a) [5] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hr' : (c.env m (E3.cellEx s.hm a) [5] 0).regs .r13 = BitVec.ofNat 64 a := hr
  refine h.handler_match (by simp) (fun q hq ↦ ?_) (by simp) (by simp) (fun p hp ↦ ?_)
  · simp only [List.mem_singleton] at hq
    subst hq
    exact align_ok hb0 h.align (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show (entryOf _).eval _ = _ + _
      rw [E.base5, hz]
      exact E3.entry_eval E.ptr (E3.pageS_eval hr' ha)
    · show (cellOf 5 (.reg .r13)).eval _ = _ + _
      rw [E.base6, hz]
      exact E3.cell_eval E.pgp (E3.low16_eval hr') (Nat.mod_lt _ (by decide))

/-- A word a leaf spilled at the frame slot `o` (region `0`'s `o + 8`). -/
theorem spill_word {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {o : Nat} (hle : o + 16 ≤ frameBytes) {v : Sym}
    (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (v, i)) :
    WordAt m'.dmem (c.slot o) 8 (v.eval (c.env m ex ro ret)).toNat := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have := E3.wordAt_of_write hm hb0 (o := o + 8) (n := 8) (by omega) hw
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
  rwa [slot_eq c o] at this

/-- **The put of `g^K` in `a2`** (`5074`, `5143`), from its cut: the cell `a2` below `used` (R13,
R14), the word `v` (`g^K`, `0`, `0`) at `1024(%rsp)`, its first lane at `112(%rsp)` too. -/
theorem pow_put {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {st : MachineState}
    (H : ModeRun c s0 L m0 o1 a2 a3 s st.data) {j jSp iSp jCf iCf : Nat}
    {cP cS cC : List Nat} {lv lvS lvC : List Leaf} {Ssp Scf : SState}
    (hw : NativeRustcX64.Sym.run ExecuteMem.code jt cP j sPutA2 = some lv)
    (hcls : putLeaves powKind .r14 jSp jCf lv = true)
    (hwSp : NativeRustcX64.Sym.run ExecuteMem.code jt [] jSp sNone =
      some [⟨[], Ssp, .call memSpreadLabel iSp⟩]) (hSsp : callLeaf Ssp = true)
    (hwS : NativeRustcX64.Sym.run ExecuteMem.code jt cS iSp sNone = some lvS)
    (hkS : okLeaves (.load 0 152 8) lvS = true ∧ errLeaves (.load 0 152 8) lvS = true)
    (hwCf : NativeRustcX64.Sym.run ExecuteMem.code jt [] jCf sNone =
      some [⟨[], Scf, .call memConflictLabel iCf⟩]) (hScf : callLeaf Scf = true)
    (hwC : NativeRustcX64.Sym.run ExecuteMem.code jt cC iCf sNone = some lvC)
    (hkC : errLeaves (.load 0 152 8) lvC = true)
    (hpc : st.pc = Host.addrOf (k + j)) (hlt : a2 < s.mem.used)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 a2) (h14 : reg st.data .r14 = BitVec.ofNat 64 a2)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    {v : E} (hv : WordE st.data.dmem (c.slot 1024) v)
    (h112 : WordAt st.data.dmem (c.slot 112) 8 v.c0.lane.toNat)
    (hv12 : v.c1.lane.toNat = 0 ∧ v.c2.lane.toNat = 0)
    (hconf : MemConflictSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {x : Mem GPow} {mode : DerefMode} (hmode : derefMode x s0.r a2 a3 mode = s.mem.put a2 v) :
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 x) st := by
  have ha : a2 < 2 ^ 32 := by have := H.lt2; unfold maxCells at this; omega
  refine put_run hpl h0 H hw hcls hwSp hSsp hwS hkS hwCf hScf hwC hkC hpc hlt ha
    (H.run.on.putA2Match hlt ha h13) h14 h13 h15 hv hv ⟨by decide, by decide⟩
    ⟨E3.slot_load (o := 112) h112, ?_, ?_⟩ hconf hspread hbaby hmode
    fun st' hpc' H' hrsi h13' h15' cont ↦
      cont st' hpc' (H'.tail (hrsi.trans (ptr2_eval _ _ _ _)) h13' h15')
  · rw [hv12.1]; rfl
  · rw [hv12.2]; rfl

/-- **From `g^K` again** (`iB`: `5053`, `5122`; `sPowB`), `K`'s stride covered (R12, RBX
`K % 64`), R14 `a2`: `g^K` spilled; `a2` not covered, `Mem::grow` (`iG`) and its return walk to
the put (`iP`); then the put of `v` (`g^K`, `0`, `0`) in `a2` (`pow_put`); or the bounds panic. -/
theorem pow_tail {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {iB iG iP jSp iSp jCf iCf : Nat} {cB cG cP cS cC : List Nat}
    {SB0 SB1 SB2 SG SR Ssp Scf : SState} {lvP lvS lvC : List Leaf}
    (hwB : NativeRustcX64.Sym.run ExecuteMem.code jt cB iB sPowB =
      some [⟨[(strideC, true)], SB0, .at 8085⟩,
        ⟨[(usedLeC, true), (strideC, false)], SB1, .at iG⟩,
        ⟨[(usedLeC, false), (strideC, false)], SB2, .at iP⟩])
    (hB0 : SB0.reg .rsp = some (.ptr 0 8) ∧ writesWithin SB0 [(0, 968, 976)] = true)
    (hB1 : SpillLeaf SB1)
    (hB1r : SB1.reg .rdi = some (.ptr 2 0) ∧ SB1.reg .rsi = some (.un .trunc .W32 (.reg .r14)))
    (hB2 : SpillLeaf SB2)
    (hwG : NativeRustcX64.Sym.run ExecuteMem.code jt [] iG sNone =
      some [⟨[], SG, .call memGrowLabel (iG + 1)⟩]) (hSG : callLeaf SG = true)
    (hwR : NativeRustcX64.Sym.run ExecuteMem.code jt cG (iG + 1) sNone = some [⟨[], SR, .at iP⟩])
    (hR : SR.reg .rsp = some (.ptr 0 8) ∧ SR.mem = [] ∧ Keeps SR [.r13, .r14, .r15])
    (hwP : NativeRustcX64.Sym.run ExecuteMem.code jt cP iP sPutA2 = some lvP)
    (hkP : putLeaves powKind .r14 jSp jCf lvP = true)
    (hwSp : NativeRustcX64.Sym.run ExecuteMem.code jt [] jSp sNone =
      some [⟨[], Ssp, .call memSpreadLabel iSp⟩]) (hSsp : callLeaf Ssp = true)
    (hwS : NativeRustcX64.Sym.run ExecuteMem.code jt cS iSp sNone = some lvS)
    (hkS : okLeaves (.load 0 152 8) lvS = true ∧ errLeaves (.load 0 152 8) lvS = true)
    (hwCf : NativeRustcX64.Sym.run ExecuteMem.code jt [] jCf sNone =
      some [⟨[], Scf, .call memConflictLabel iCf⟩]) (hScf : callLeaf Scf = true)
    (hwC : NativeRustcX64.Sym.run ExecuteMem.code jt cC iCf sNone = some lvC)
    (hkC : errLeaves (.load 0 152 8) lvC = true)
    {st : MachineState} (H : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + iB)) {K : Nat} (hcov : K / 64 < s.mem.g.strides.size)
    (hrbx : reg st.data .rbx = BitVec.ofNat 64 (K % 64))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (K / 64)) (h11 : reg st.data .r11 = c.ma)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 a2) (h15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    (hgrow : MemGrowSpec c.rt c.S) (hconf : MemConflictSpec c.rt c.S)
    (hspread : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos) {v : E}
    (hv0 : v.c0 = s.mem.g.pow K) (hv12 : v.c1.lane.toNat = 0 ∧ v.c2.lane.toNat = 0)
    {x : Mem GPow} {mode : DerefMode} (hmode : derefMode x s0.r a2 a3 mode = s.mem.put a2 v) :
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 x) st := by
  have ha : a2 < 2 ^ 32 := by have := H.lt2; unfold maxCells at this; omega
  have hon := H.run.on
  have hnw := hon.frame_noWrap
  obtain ⟨hwf, hm⟩ := pow_env H hcov h11 h12 (iS := .reg .rbx) (fun _ _ _ ↦ hrbx) (al := [120])
    (by decide) 0
  set env := c.env st.data [(s.hm.gh.strides + BitVec.ofNat 64 (8 * (K / 64)), 8),
    (addrOf lcpiLabel, 16)] [5, 6] 0 with henv
  have hy : (powS (.reg .rbx)).eval env = (s.mem.g.pow K).lane.toBitVec := powS_at H hcov hrbx
  have hu : env.load 2 736 8 = BitVec.ofNat 64 s.mem.used := E3.mem_load hon.held.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by
    have := E1.wordAt_lt hon.held.mem.mem.used; simpa using this
  have h14' : (Sym.un .trunc .W32 (.reg .r14)).eval env = BitVec.ofNat 64 a2 := trunc32_eval h14 ha
  have hle : ∀ b, usedLeC.eval env = b → (s.mem.used ≤ a2 ↔ b = true) := fun b hb ↦ by
    rw [show usedLeC.eval env = _ from usedLe_eval hu h14' hu64 (by omega)] at hb
    subst hb; simp
  -- `g^K`, `0`, `0` spilled at `1024(%rsp)`, `g^K` at `112(%rsp)`.
  have spilled : ∀ {S : SState} {st1 : MachineState}, SpillLeaf S → Match env S st1.data →
      WordE st1.data.dmem (c.slot 1024) v ∧
        WordAt st1.data.dmem (c.slot 112) 8 v.c0.lane.toNat := by
    intro S st1 hS hm1
    obtain ⟨-, -, w1032, w120, w1040, w1048, -, -⟩ := hS
    have hq : ((powS (.reg .rbx)).eval env).toNat = v.c0.lane.toNat := by rw [hy, hv0]; rfl
    have hz : ((Sym.lit 0).eval env).toNat = 0 := rfl
    refine ⟨wordE_of_slots (hq ▸ spill_word hm1 (o := 1024) (by decide) w1032) ?_ ?_,
      hq ▸ spill_word hm1 (o := 112) (by decide) w120⟩
    · rw [hv12.1]; exact hz ▸ spill_word hm1 (o := 1032) (by decide) w1040
    · rw [hv12.2]; exact hz ▸ spill_word hm1 (o := 1040) (by decide) w1048
  refine walk_then hpl hwB hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨c1, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨c1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The bounds panic.
    exact (H.leaf hwf hm1 hB0.1 hB0.2 (by decide) (by simp) rfl rfl).run.on.panic hpl wC8085
      boundsCheck_stop hpc1 ModesPost.stop
  · -- `a2` not covered: `Mem::grow`, then the put.
    have hle' : s.mem.used ≤ a2 := (hle _ c1).2 rfl
    have H1 := H.leaf hwf hm1 hB1.1 hB1.2.1 (by decide) (by simp) rfl rfl
    obtain ⟨hv1, h1121⟩ := spilled hB1 hm1
    have rdi1 : reg st1.data .rdi = c.ma := (hm1.regs .rdi _ hB1r.1).trans (ptr2_eval _ _ _ _)
    have rsi1 : reg st1.data .rsi = BitVec.ofNat 64 a2 := (hm1.regs .rsi _ hB1r.2).trans h14'
    have r13 : reg st1.data .r13 = BitVec.ofNat 64 a2 :=
      (hm1.regs .r13 _ hB1.2.2.2.2.2.2.1).trans h14'
    have r14 : reg st1.data .r14 = BitVec.ofNat 64 a2 :=
      (hB1.2.2.2.2.2.2.2.reg hm1 .r14 (by simp)).trans h14
    have r15 : reg st1.data .r15 = BitVec.ofNat 64 a3 :=
      (hB1.2.2.2.2.2.2.2.reg hm1 .r15 (by simp)).trans h15
    have hbN : (BitVec.ofNat 64 a2).toNat = a2 := E1.toNat_ofNat_lt (by omega)
    refine H1.call (Wc := fun _ ↦ False) (eb := []) (x' := s.mem.grow a2) (rt := fun _ _ ↦ True)
      hpl h0 hwG hSG hpc1 (hgrow s.σ s.hm s.mem s.tb)
      (fun m1 hr _ _ hpre ↦ ⟨by rw [hr .rdi (by decide), rdi1]; exact hpre,
        by rw [hr .rsi (by decide), rsi1, hbN]; exact ha,
        by rw [hr .rsi (by decide), rsi1, hbN]; exact hle'⟩)
      (fun m1 m'' hr hq ↦ by
        rw [hr .rdi (by decide), rdi1, hr .rsi (by decide), rsi1, hbN] at hq
        exact hq)
      (fun p hp ↦ hp.elim) hbaby ModesPost.stop
      fun st2 hpc2 σ' hm2 tb' hrun _ _ _ _ hkeep hsaved ↦ ?_
    have H2 := hrun rfl
    obtain ⟨hwf2, hmm2⟩ := H2.run.on.none_match 0
    refine walk_then hpl hwR hwf2 ⟨trivial, trivial⟩ hpc2 hmm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have H3 := H2.quiet0 hwf2 hm3 hR.1 hR.2.1
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 hR.2.1
    have hk3 : ∀ p, InRange c.R walkFrame p → st3.data.dmem.get? p = st1.data.dmem.get? p :=
      fun p hp ↦ by rw [hd3]; exact hkeep p hp id
    have kept : ∀ r ∈ [Reg64.r13, .r14, .r15], reg st3.data r = reg st1.data r := fun r hr ↦
      (hR.2.2.reg hm3 r hr).trans (hsaved r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rfl))
    exact pow_put hpl h0 H3 hwP hkP hwSp hSsp hwS hkS hwCf hScf hwC hkC hpc3
      (by show a2 < a2 + 1; omega) ((kept .r13 (by simp)).trans r13)
      ((kept .r14 (by simp)).trans r14) ((kept .r15 (by simp)).trans r15)
      (wordE_keepF hnw (by decide) hk3 hv1)
      (wordAt_keep h1121 fun p hp ↦ hk3 p (slot_walkFrame hnw (by decide) (by decide) hp))
      hv12 hconf hspread hbaby (by rw [hmode, ← put_ensure, ensure_ge hle'])
  · -- `a2` covered: the put.
    have hlt : a2 < s.mem.used := by have := mt (hle _ c1).1; simp at this; omega
    have H2 := H.leaf hwf hm1 hB2.1 hB2.2.1 (by decide) (by simp) rfl rfl
    obtain ⟨hv1, h1121⟩ := spilled hB2 hm1
    exact pow_put hpl h0 H2 hwP hkP hwSp hSsp hwS hkS hwCf hScf hwC hkC hpc1 hlt
      ((hm1.regs .r13 _ hB2.2.2.2.2.2.2.1).trans h14')
      ((hB2.2.2.2.2.2.2.2.reg hm1 .r14 (by simp)).trans h14)
      ((hB2.2.2.2.2.2.2.2.reg hm1 .r15 (by simp)).trans h15) hv1 h1121 hv12 hconf hspread hbaby
      hmode

omit [Host] in
/-- `K`'s 32 bits, from its 64. -/
theorem setWidth32_ofNat (K : Nat) :
    (BitVec.ofNat 64 K).setWidth 32 = BitVec.ofNat 32 K := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **`PowOk`** from the callees' contracts: `g^k` and its home slot (`pow_start`), `GPow::note`
(`note_step`, `Index::insert`), the put of `g^k` in `a2` (`pow_tail`). -/
theorem pow_ok (hnote : MemNoteSpec c.rt c.S) (hgrow : MemGrowSpec c.rt c.S)
    (hconf : MemConflictSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S) : PowOk c := by
  intro s0 s L m0 o1 a2 a3 k mode st hc hpl h0 H hpc h11 h12 h13 h14 h15 hkI hcov
  have hbaby := babyBlocksPos
  have hmI : maxIndex = 2 ^ 30 := rfl
  have hK32 : powK s0.r mode < 2 ^ 32 := by omega
  have hcov' : powK s0.r mode / 64 < s.mem.g.strides.size := by
    exact of_decide_eq_true hcov
  obtain ⟨i1, i2, i3, i4⟩ := ins_leaves
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, -, m13, -⟩ := move_leaves
  obtain ⟨sp1, sp2, sp3, sp4, r1, r2, r3, r4⟩ := spill_leaves
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := put_pow_kinds
  -- Past the note: `pow_tail`, with the `Mem` `gNote K` and `put(a2, g^K)` its `derefMode`.
  have tail : ∀ {iB iG iP jSp iSp jCf iCf : Nat} {cB cG cP cS cC : List Nat}
      {SB0 SB1 SB2 SG SR Ssp Scf : SState} {lvP lvS lvC : List Leaf},
      NativeRustcX64.Sym.run ExecuteMem.code jt cB iB sPowB =
        some [⟨[(strideC, true)], SB0, .at 8085⟩,
          ⟨[(usedLeC, true), (strideC, false)], SB1, .at iG⟩,
          ⟨[(usedLeC, false), (strideC, false)], SB2, .at iP⟩] →
      (SB0.reg .rsp = some (.ptr 0 8) ∧ writesWithin SB0 [(0, 968, 976)] = true) →
      SpillLeaf SB1 →
      (SB1.reg .rdi = some (.ptr 2 0) ∧ SB1.reg .rsi = some (.un .trunc .W32 (.reg .r14))) →
      SpillLeaf SB2 →
      NativeRustcX64.Sym.run ExecuteMem.code jt [] iG sNone =
        some [⟨[], SG, .call memGrowLabel (iG + 1)⟩] → callLeaf SG = true →
      NativeRustcX64.Sym.run ExecuteMem.code jt cG (iG + 1) sNone = some [⟨[], SR, .at iP⟩] →
      (SR.reg .rsp = some (.ptr 0 8) ∧ SR.mem = [] ∧ Keeps SR [.r13, .r14, .r15]) →
      NativeRustcX64.Sym.run ExecuteMem.code jt cP iP sPutA2 = some lvP →
      putLeaves powKind .r14 jSp jCf lvP = true →
      NativeRustcX64.Sym.run ExecuteMem.code jt [] jSp sNone =
        some [⟨[], Ssp, .call memSpreadLabel iSp⟩] → callLeaf Ssp = true →
      NativeRustcX64.Sym.run ExecuteMem.code jt cS iSp sNone = some lvS →
      (okLeaves (.load 0 152 8) lvS = true ∧ errLeaves (.load 0 152 8) lvS = true) →
      NativeRustcX64.Sym.run ExecuteMem.code jt [] jCf sNone =
        some [⟨[], Scf, .call memConflictLabel iCf⟩] → callLeaf Scf = true →
      NativeRustcX64.Sym.run ExecuteMem.code jt cC iCf sNone = some lvC →
      errLeaves (.load 0 152 8) lvC = true →
      ∀ {st1 : MachineState}, (∀ r ∈ [Reg64.rsi, .r12, .r13, .r14, .r15],
        reg st1.data r = reg st.data r) →
      ∀ st2 : MachineState, st2.pc = Host.addrOf (k + iB) → ∀ s' : LS,
      ModeRun c s0 L m0 o1 a2 a3 s' st2.data → s'.mem = s.mem.gNote (powK s0.r mode) →
      NoteRegs c (powK s0.r mode) st1.data st2.data →
      Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 s.mem) st2 := by
    intro iB iG iP jSp iSp jCf iCf cB cG cP cS cC SB0 SB1 SB2 SG SR Ssp Scf lvP lvS lvC hwB hB0
      hB1 hB1r hB2 hwG hSG hwR hR hwP hkP hwSp hSsp hwS hkS hwCf hScf hwC hkC st1 hk1 st2 hpc2
      s' H2 hx hN
    refine pow_tail hpl h0 hwB hB0 hB1 hB1r hB2 hwG hSG hwR hR hwP hkP hwSp hSsp hwS hkS hwCf
      hScf hwC hkC H2 hpc2 (by rw [hx, gNote_strides hcov]; exact hcov') hN.rbx hN.r12 hN.r11
      (hN.r14.trans ((hk1 .r14 (by simp)).trans h14))
      (hN.r15.trans ((hk1 .r15 (by simp)).trans h15)) hgrow hconf hspread hbaby
      (v := ofK (s'.mem.gPow (powK s0.r mode))) rfl ⟨rfl, rfl⟩ ?_
    cases mode with
    | cell => exact absurd rfl hc
    | pc => rw [hx]; rfl
    | fp => rw [hx]; rfl
  cases mode with
  | cell => exact absurd rfl hc
  | pc =>
    refine pow_start hpl w4870 panic_leaves.1 pow_leaves.1 H hpc hcov' h11 h12
      (fun _ _ _ ↦ kLo_eval (trunc32_eval h13 hK32)) ModesPost.stop fun st1 hpc1 H1 hT hk1 ↦ ?_
    refine note_step hpl h0 w4899 w4907 wC5050 (call_leaves _ (by simp)) w5051 i1 ⟨m1, m2⟩ i2 m3
      ⟨m4, m5⟩ m11 H1 hpc1 hT hcov hkI (fun {m ex ro ret} _ h ↦ ?_)
      ((hk1 .r12 (by simp)).trans h12) hnote hbaby ModesPost.stop
      fun st2 hpc2 s' H2 hx hN ↦ ?_
    · have e : kPc.eval (c.env m ex ro ret) = BitVec.ofNat 64 (s0.r.pc + 2) :=
        trunc32_eval (h.trans ((hk1 .r13 (by simp)).trans h13)) hK32
      rw [e]
      exact setWidth32_ofNat _
    exact tail w5053 (panic_leaves.2.2 _ (by simp)) sp1 ⟨r1, r2⟩ sp2 wC6836 (call_leaves _ (by simp))
      w6837 grow_ret_leaves.1 w5074 (p1 _ w5074) wC5112 (call_leaves _ (by simp)) w5113
      (p3 _ w5113) wC6775 (call_leaves _ (by simp)) w6776 (p5 _ w6776) hk1 st2 hpc2 s' H2 hx hN
  | fp =>
    have hfp : ∀ {ex ro ret}, (Sym.load 0 56 8).eval (c.env st.data ex ro ret) =
        BitVec.ofNat 64 s0.r.fp := E3.slot_load (o := 48) H.run.iter.2.2.2.2.1
    refine pow_start hpl w4926 panic_leaves.2.1 pow_leaves.2 H hpc hcov' h11 h12
      (fun _ _ _ ↦ kLo_eval hfp) ModesPost.stop fun st1 hpc1 H1 hT hk1 ↦ ?_
    refine note_step hpl h0 w4956 w4964 wC5119 (call_leaves _ (by simp)) w5120 i3 ⟨m6, m7⟩ i4 m8
      ⟨m9, m10⟩ m13 H1 hpc1 hT hcov hkI (fun {m ex ro ret} Hm _ ↦ ?_)
      ((hk1 .r12 (by simp)).trans h12) hnote hbaby ModesPost.stop
      fun st2 hpc2 s' H2 hx hN ↦ ?_
    · have e : kFp.eval (c.env m ex ro ret) = BitVec.ofNat 64 s.r.fp :=
        E3.slot_load (o := 92) Hm.run.on.held.fp
      rw [e, Hm.same.1]
      exact setWidth32_ofNat _
    exact tail w5122 (panic_leaves.2.2 _ (by simp)) sp3 ⟨r3, r4⟩ sp4 wC6842 (call_leaves _ (by simp))
      w6843 grow_ret_leaves.2 w5143 (p2 _ w5143) wC5181 (call_leaves _ (by simp)) w5182
      (p4 _ w5182) wC6796 (call_leaves _ (by simp)) w6797 (p6 _ w6797) hk1 st2 hpc2 s' H2 hx hN

end

#guard_axioms pow_ok

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

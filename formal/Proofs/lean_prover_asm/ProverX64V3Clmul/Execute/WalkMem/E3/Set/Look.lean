module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E3.Cell
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the cell's lookup and store

`SetSt`: the handler's state past the entry, the loop at some `s'` (the entry's `s` with the
`Mem`, the runtime and `TABLE` changed). From the lookup (`.LBB484_612`, 3673), `a < used`, the
walk `wLook` reads the cell (`cellEx`'s regions `5`, `6`):

- its page past the page table's length: the bounds panic at 8083, which `a < used` excludes;
- written with another word: `Mem::conflict`'s call (6689), `set_look`'s `hconf`;
- else the cell stored (`k`, `written`), at 3703 (`.LBB484_618`), CL whether it was linked.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode)
open ProverAsm.Model.Execute (Op maxCells Cell CellState)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {o : Nat} {kv : E}

/-- **The handler past the entry**, the cell `a` in range, the loop at `s'`: `s` at the entry `m0`;
at `m`, the loop in `s'` (`On`), a step from `m0`, the locals and the bytecode count's slot kept;
R15 `a`; RBX, RBP, R14 `k`'s lanes, spilled to `1024(%rsp)`, `1032`, `1040`; `s'` but for the
`Mem`, the runtime and `TABLE` the entry's. -/
structure SetSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (a : Nat) (kv : E) (s' : LS)
    (m : MachineData) : Prop where
  on0 : On c s L m0
  on : On c s' L m
  step : Step c s s' [] m0 m
  keeps : KeepsLocals c false m0 m
  count : WordAt m.dmem (c.slot 1264) 8 (s.r.bytecodeCount s.r.pc - 1)
  lt : a < maxCells
  r15 : reg m .r15 = BitVec.ofNat 64 a
  lanes : (reg m .rbx).toNat = kv.c0.lane.toNat ∧ (reg m .rbp).toNat = kv.c1.lane.toNat ∧
    (reg m .r14).toNat = kv.c2.lane.toNat
  spills : WordAt m.dmem (c.slot 1024) 8 kv.c0.lane.toNat ∧
    WordAt m.dmem (c.slot 1032) 8 kv.c1.lane.toNat ∧ WordAt m.dmem (c.slot 1040) 8 kv.c2.lane.toNat
  same : s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk

/-- Past the entry, the loop at the entry's state. -/
theorem EntSt.toSet {m0 m : MachineData} {a : Nat} (h0 : On c s L m0) (h : EntSt c s L m0 a kv m) :
    SetSt c s L m0 a kv s m :=
  ⟨h0, h.on, h.step, h.keeps, h.count, h.lt, h.r15, h.lanes, h.spills, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The lookup's arithmetic -/

section
variable [Kraken.Labels] {env : Env}

omit [Host] [Kraken.Labels] in
theorem low8_replaceLow (v : BitVec 64) (y : BitVec 8) : BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

omit [Host] in
/-- The state byte against `v`. -/
theorem state_eval {n v : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256)
    (hv : v < 256) :
    (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit v)).eval env = decide (n = v) := by
  show CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (env.load 6 28 1)) (BitVec.ofNat 64 v) = _
  rw [h]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [UnOp.apply, low, ext, Width.bits] at this
    omega
  · rintro rfl
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, low, ext, Width.bits]

omit [Host] in
/-- A lane of the cell against a register. -/
theorem lane_eval {off w : Nat} {r : Reg64} (h : env.load 6 off 8 = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.load 6 off 8) (.reg r)).eval env = decide (w = (env.regs r).toNat) := by
  show CmpOp.apply .eq .W64 (env.load 6 off 8) (env.regs r) = _
  rw [h]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he; rw [← he, E1.toNat_ofNat_lt hw]
  · intro he; rw [he]; simp

omit [Host] in
/-- **The page's bound**: `a >> 16` below the page table's length. -/
theorem page_eval {a n : Nat} (h15 : env.regs .r15 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hn : env.load 2 16 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16))
      (.load 2 16 8)).eval env = decide (a / pageCells < n) := by
  show CmpOp.apply .ult .W64 (Sym.eval env (.bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)))
    (env.load 2 16 8) = _
  rw [pageS_eval h15 ha, hn]
  have hp : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hp, E1.toNat_ofNat_lt hn64]

omit [Host] in
/-- **CL after the store**: its low byte compared with `1`, whether the old state was `1`. -/
theorem lkRcx_eval {n : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256) :
    CmpOp.apply .eq .W8 (lkRcx.eval env) (BitVec.ofNat 64 1) = decide (n = 1) := by
  have hc := state_eval h hn (v := 1) (by decide)
  show (low .W8 (BinOp.apply .merge .W8 _ _) == low .W8 (BitVec.ofNat 64 1)) = _
  simp only [BinOp.apply, low, Width.bits, low8_replaceLow]
  rw [← hc]
  show (BitVec.setWidth 8 (if SBool.eval env _ then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) ==
    BitVec.setWidth 8 (BitVec.ofNat 64 1)) = _
  cases SBool.eval env _ <;> rfl

end

omit [Host] in
theorem stateCode_lt (x : CellState) : stateCode x < 256 := by cases x <;> decide

omit [Host] in
theorem stateCode_eq_two (x : CellState) : stateCode x = 2 ↔ x = .written := by
  cases x <;> decide

omit [Host] in
theorem stateCode_eq_one (x : CellState) : stateCode x = 1 ↔ x = .linked := by
  cases x <;> decide

omit [Host] in
/-- Two words with equal lanes are equal. -/
theorem word_eq {x y : E} (h0 : x.c0.lane.toNat = y.c0.lane.toNat)
    (h1 : x.c1.lane.toNat = y.c1.lane.toNat) (h2 : x.c2.lane.toNat = y.c2.lane.toNat) : x = y :=
  E.ext_c (K.lane_injective (UInt64.toNat_inj.mp h0)) (K.lane_injective (UInt64.toNat_inj.mp h1))
    (K.lane_injective (UInt64.toNat_inj.mp h2))

/-! ## A store to a cell of the `Mem` -/

/-- **A store to the `Mem`'s blocks is a step**: memory changed only in fixed regions and the
`Mem`'s blocks, which stay the blocks. -/
theorem Step.of_mem {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions (s.regions c) p) {x : ProverAsm.Model.Execute.Mem GPow}
    (hb : s.hm.blocks x = s.hm.blocks s.mem) : Step c s { s with mem := x } [] m m' := by
  have hbl : ({ s with mem := x } : LS).blocks = s.blocks := by
    rw [LS.blocks_eq, LS.blocks_eq]; exact congrArg (· ++ _) hb
  have hr := Step.refl h
  have ht : Hints.tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  refine ⟨(h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hW p hw)).mono
    (fun p hp ↦ .inl hp) fun p hp ↦ hp, ?_, fun b hb' ↦ .inl ?_, hr.table, hr.g⟩
  · rw [hbl]; exact hr.live
  · rw [hbl] at hb'; simpa only [ht, List.append_nil] using hb'

/-- **A cell stored, in the `Mem`'s `MemFullAt`**: memory changed only in cell `a`'s 32 bytes,
which hold `y`. -/
theorem Held.setCell {d d' : DataMem} (H : Held c s d) {a : Nat} (ha : a < pageCells * s.mem.pages)
    (hag : ∀ p, ¬ InRange (cellAddr s.hm.pg a) 32 p → d'.get? p = d.get? p)
    {y : Cell} (hy : CellAt d' (cellAddr s.hm.pg a) y) (hyl : y.state = .linked → a < s.mem.used) :
    MemFullAt d' c.ma s.hm (s.mem.setCell a y) := by
  have hD := H.memHeld.disj
  have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine H.mem.setCell hD (fun hm0 ↦ ?_) (fun hm0 q hq ↦ ?_) ha hag hy hyl
  · have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, hbt, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    exact ⟨hnw, hbt⟩
  · have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨-, -, -, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    apply hapE
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
    · exact List.mem_append_right _ (LS.mem_blocks.1
        ((s.hm.blocks_perm s.mem).mem_iff.mpr (List.mem_append_left _ hq)))

omit [Host] in
/-- `Mem::ensure` of a covered cell. -/
theorem ensure_of_lt {x : ProverAsm.Model.Execute.Mem GPow} {a : Nat} (h : a < x.used) :
    x.ensure a = x := by
  unfold ProverAsm.Model.Execute.Mem.ensure
  split
  · omega
  · rfl

/-! ## The lookup -/

/-- **The lookup and the store** (3673): `a < used`, the cell read; written with another word:
`Mem::conflict`'s call (6689); else the cell holds `k`, written (3703), CL `1` if it was linked. -/
theorem set_look (hpl : Placed ExecuteMem.code k) {m0 m : MachineData} {a : Nat} {s' : LS}
    (h : SetSt c s L m0 a kv s' m) (hlt : a < s'.mem.used) {R : MachineState → Prop}
    (hconf : ∀ st : MachineState, st.pc = Host.addrOf (k + 6689) → SetSt c s L m0 a kv s' st.data →
      (s'.mem.cells a).state = .written ∧ (s'.mem.cells a).word ≠ kv →
      Eventually (step1 Host.exe) R st)
    (hstore : ∀ st : MachineState, st.pc = Host.addrOf (k + 3703) →
      SetSt c s L m0 a kv { s' with mem := (s'.mem.setCell a
        ({ s'.mem.cells a with word := kv, state := .written } : Cell)) } st.data →
      ¬ ((s'.mem.cells a).state = .written ∧ (s'.mem.cells a).word ≠ kv) →
      CmpOp.apply .eq .W8 (reg st.data .rcx) (BitVec.ofNat 64 1) =
        decide ((s'.mem.cells a).state = .linked) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3673)⟩ := by
  have H := h.on.held
  have hpg : a < pageCells * s'.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : a / pageCells < s'.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have ha32 : a < 2 ^ 32 := by have := h.lt; unfold maxCells at this; omega
  have hwf := On.cell_wf h.on hpg 0
  have hb5 := cellEx_base5 (c := c) (s := s') m a [5] 0
  have hb6 := cellEx_base6 (c := c) (s := s') m a [5] 0
  have h15 : (c.env m (cellEx s'.hm a) [5] 0).regs .r15 = BitVec.ofNat 64 a := h.r15
  have hptr : (c.env m (cellEx s'.hm a) [5] 0).load 2 8 8 = s'.hm.pt.ptr :=
    (mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : (c.env m (cellEx s'.hm a) [5] 0).load 5 0 8 = s'.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hcell := H.mem.mem.pages.cell a hpg
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hm : Match (c.env m (cellEx s'.hm a) [5] 0) s3673 m :=
    h.on.handler_match (by simp) (by simp) (by simp) (by simp) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show entryA.eval _ = _ + _
        rw [hb5, hz]
        exact entry_eval hptr (pageS_eval h15 ha32)
      · show cellA.eval _ = _ + _
        rw [hb6, hz]
        exact cell_eval hpgp (low16_eval h15) (Nat.mod_lt _ (by decide)))
  -- The cell's words, as the walk loads them.
  have hld28 : (c.env m (cellEx s'.hm a) [5] 0).load 6 28 1 =
      BitVec.ofNat 64 (stateCode (s'.mem.cells a).state) := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.state
  have hlane : ∀ {off w : Nat}, WordAt m.dmem (cellAddr s'.hm.pg a + BitVec.ofNat 64 off) 8 w →
      (c.env m (cellEx s'.hm a) [5] 0).load 6 off 8 = BitVec.ofNat 64 w := fun hw ↦ by
    apply E1.load_of_wordAt; rw [hb6]; exact hw
  have hld0 := hlane (off := 0) (w := (s'.mem.cells a).word.c0.lane.toNat)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)
  have hld8 := hlane (off := 8) hcell.c1
  have hld16 := hlane (off := 16) hcell.c2
  have hlen : (c.env m (cellEx s'.hm a) [5] 0).load 2 16 8 = BitVec.ofNat 64 s'.mem.pages :=
    mem_load (o := 16) H.mem.mem.pages.len
  have hsc := stateCode_lt (s'.mem.cells a).state
  have hl64 : ∀ q : K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  have hreg : ∀ r : Reg64, (c.env m (cellEx s'.hm a) [5] 0).regs r = reg m r := fun _ ↦ rfl
  have hnw := h.on.frame_noWrap
  have hsl : ∀ o : Nat, c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := fun o ↦ by
    simpa using (c.slot_add o 0).symm
  -- A frame byte is not one of the cell's: the cell is in its page's block.
  have hnwPg := (H.live _ (page_block hpg)).2.2
  have notCell : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (cellAddr s'.hm.pg a) 32 p :=
    fun p hf hc ↦ H.frame_not_block hf ⟨_, page_block hpg, cell_in_page hnwPg hc⟩
  have slotF : ∀ {o n : Nat} {p : BitVec 64}, o + 8 + n ≤ frameBytes → 0 < n →
      InRange (c.slot o) n p → InRange (c.R - 8#64) frameBytes p := fun hle hn hp ↦ by
    have := slot_range hnw hle hn hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [Runtime.inRange_iff hnw']
    omega
  have localF : ∀ {p : BitVec 64}, (slotBytes c p ∨ iterBytes c p ∨ (false = true ∧ hintLoopBytes c p)) →
      InRange (c.R - 8#64) frameBytes p := fun hp ↦ by
    obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
    have := localRanges_le false r hr
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [Runtime.inRange_iff hnw']
    omega
  -- **The conflict leaves**: no store; the cell written with another word.
  have conf : ∀ st : MachineState, ∀ S ∈ [wLook.S2, wLook.S3, wLook.S4],
      Match (c.env m (cellEx s'.hm a) [5] 0) S st.data → st.pc = Host.addrOf (k + 6689) →
      (s'.mem.cells a).state = .written → (s'.mem.cells a).word ≠ kv →
      Eventually (step1 Host.exe) R st := by
    intro st S hS hm1 hpc1 hw hne
    obtain ⟨hmem, hrsp, h15', hbx, hbp, h14⟩ := look_conf S hS
    have hd : st.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem
    have hrs : rspOf st.data = rspOf m := (hm1.regs .rsp _ hrsp).trans (hm.regs .rsp _ rfl).symm
    have hdf : st.data.df = m.df := hm1.df.trans hm.df.symm
    have hr : ∀ r : Reg64, S.reg r = some (.reg r) → reg st.data r = reg m r :=
      fun r hr ↦ hm1.regs r _ hr
    have hstep : Step c s' s' [] m st.data :=
      Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
        (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
    have hon1 := h.on.congr hd hrs hdf
    refine hconf st hpc1 ⟨h.on0, hon1, Step.trans h.on0 h.on h.step hstep, fun p hp ↦ ?_,
      hd ▸ h.count, h.lt, by rw [hr _ h15']; exact h.r15,
      by rw [hr _ hbx, hr _ hbp, hr _ h14]; exact h.lanes, hd ▸ h.spills, h.same⟩ ⟨hw, hne⟩
    rw [hd]; exact h.keeps p hp
  -- **The store leaves**: the cell holds `k`, written.
  have store : ∀ st : MachineState, Match (c.env m (cellEx s'.hm a) [5] 0) wLook.S1 st.data →
      st.pc = Host.addrOf (k + 3703) →
      ¬ ((s'.mem.cells a).state = .written ∧ (s'.mem.cells a).word ≠ kv) →
      Eventually (step1 Host.exe) R st := by
    intro st1 hm1 hpc1 hnc
    obtain ⟨hw, h0, h8, h16, hcnt, hst2, hrsp, h15', hbx, hbp, h14, hrcx⟩ := look_store
    have hb6r : (c.env m (cellEx s'.hm a) [5] 0).regions[6]? = some (cellAddr s'.hm.pg a, 32) :=
      rfl
    have hb0r : (c.env m (cellEx s'.hm a) [5] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have hspill : ∀ {o v : Nat}, WordAt m.dmem (c.slot o) 8 v →
        WordAt (c.env m (cellEx s'.hm a) [5] 0).mem0
          ((c.env m (cellEx s'.hm a) [5] 0).base 0 + BitVec.ofNat 64 (o + 8)) 8 v := fun hw' ↦ by
      rw [E1.env_base0, hsl]; exact hw'
    have hy := ProverX64V3Clmul.Execute.WalkMem.Match.storeCell hm1 hb6r h0 h8 h16 hcnt hst2 hcell
      (hspill h.spills.1) (hspill h.spills.2.1) (hspill h.spills.2.2)
    have hs := hm1.sameOutside_within hwf hw
    have hnwC : NoWrap (cellAddr s'.hm.pg a) 32 := hwf.noWrap 6 _ _ hb6r
    have hinC : ∀ p, (∃ q ∈ [((6 : Nat), (0 : Nat), (32 : Nat))], ∃ b sz,
        (c.env m (cellEx s'.hm a) [5] 0).regions[q.1]? = some (b, sz) ∧
        b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
        InRange (cellAddr s'.hm.pg a) 32 p := by
      rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
      simp only [List.mem_singleton] at hq
      subst hq
      rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only [Nat.add_zero] at h1 h2
      unfold NoWrap at hnwC
      rw [Runtime.inRange_iff hnwC]
      omega
    have hag : ∀ p, ¬ InRange (cellAddr s'.hm.pg a) 32 p → st1.data.dmem.get? p = m.dmem.get? p :=
      fun p hp ↦ hs p fun hw' ↦ hp (hinC p hw')
    have hM := Held.setCell H hpg hag hy (fun h' ↦ nomatch h')
    have hmemB : ∀ p, InRange (cellAddr s'.hm.pg a) 32 p →
        InRegions ((c.ma, memBytes) :: s'.hm.blocks s'.mem) p := fun p hp ↦
      ⟨_, List.mem_cons_of_mem _ (mem_blocks_page hpgi), cell_in_page hnwPg hp⟩
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
    have hrsp1 : rspOf st1.data = c.R := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp]
      exact (eval_ptr hb0r 8).trans (BitVec.sub_add_cancel _ _)
    have hdf1 : st1.data.df = false := hm1.df.trans h.on.df
    have hon1 := On.of_mem h.on hrsp1 hdf1 hk1 hs (fun p hw' ↦ .inr (hmemB p (hinC p hw'))) hM rfl
      fun p hp ↦ hag p fun hc ↦ page_not_mem H.memHeld.disj
        ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hpgi, rfl⟩, cell_in_page hnwPg hc⟩
        (Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp)
    have hstep1 := Step.of_mem h.on hk1 hs (fun p hw' ↦ ⟨_, List.mem_append_right _
      (page_block hpg), cell_in_page hnwPg (hinC p hw')⟩)
      (x := s'.mem.setCell a ({ s'.mem.cells a with word := kv, state := .written } : Cell)) rfl
    have hframe : ∀ p, InRange (c.R - 8#64) frameBytes p → st1.data.dmem.get? p = m.dmem.get? p :=
      fun p hp ↦ hag p (notCell p hp)
    have hr : ∀ r : Reg64, wLook.S1.reg r = some (.reg r) → reg st1.data r = reg m r :=
      fun r hr ↦ hm1.regs r _ hr
    refine hstore st1 hpc1 ⟨h.on0, hon1, Step.trans h.on0 h.on h.step hstep1,
      fun p hp ↦ (hframe p (localF hp)).trans (h.keeps p hp),
      wordAt_keep h.count fun p hp ↦ hframe p (slotF (by decide) (by decide) hp), h.lt,
      by rw [hr _ h15']; exact h.r15, by rw [hr _ hbx, hr _ hbp, hr _ h14]; exact h.lanes,
      ⟨wordAt_keep h.spills.1 fun p hp ↦ hframe p (slotF (by decide) (by decide) hp),
        wordAt_keep h.spills.2.1 fun p hp ↦ hframe p (slotF (by decide) (by decide) hp),
        wordAt_keep h.spills.2.2 fun p hp ↦ hframe p (slotF (by decide) (by decide) hp)⟩,
      h.same⟩ hnc ?_
    rw [show reg st1.data .rcx = lkRcx.eval (c.env m (cellEx s'.hm a) [5] 0) from hm1.regs .rcx _ hrcx,
      lkRcx_eval hld28 hsc]
    exact decide_eq_decide.mpr (stateCode_eq_one _)
  have hp64 : s'.mem.pages < 2 ^ 64 := by
    have := E1.wordAt_lt H.mem.mem.pages.len; simpa using this
  have hlane64 : ∀ q : K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  have hstB : ∀ v : Nat, v < 256 →
      (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit v)).eval
        (c.env m (cellEx s'.hm a) [5] 0) = decide (stateCode (s'.mem.cells a).state = v) :=
    fun v hv ↦ state_eval hld28 hsc hv
  have hpgB := page_eval h15 ha32 hlen hp64
  have hL0 := lane_eval (r := .rbx) hld0 (hlane64 _)
  have hL1 := lane_eval (r := .rbp) hld8 (hlane64 _)
  have hL2 := lane_eval (r := .r14) hld16 (hlane64 _)
  rw [hreg] at hL0 hL1 hL2
  rw [h.lanes.1] at hL0
  rw [h.lanes.2.1] at hL1
  rw [h.lanes.2.2] at hL2
  refine walk_then hpl wLook hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      trivial⟩
  · -- The page past the table: excluded.
    have h1 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0) (.cmp .ult .W64
      (.bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)) (.load 2 16 8)))) = true := hc.1
    rw [hpgB] at h1
    simp at h1
    omega
  · -- Not written: stored.
    have h1 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)))) = true := hc.1
    rw [hstB 2 (by decide)] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, stateCode_eq_two] at h1
    exact store st1 hm1 hpc1 fun hc' ↦ h1 hc'.1
  · -- Written, the first lane another: a conflict.
    have h1 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W64 (.load 6 0 8) (.reg .rbx)))) = true := hc.1
    have h2 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)))) = false := hc.2.1
    rw [hL0] at h1
    rw [hstB 2 (by decide)] at h2
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq,
      stateCode_eq_two] at h1 h2
    exact conf st1 _ (by simp) hm1 hpc1 h2 fun he ↦ h1 (by rw [he])
  · -- Written, the second lane another.
    have h1 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W64 (.load 6 8 8) (.reg .rbp)))) = true := hc.1
    have h2 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)))) = false := hc.2.2.1
    rw [hL1] at h1
    rw [hstB 2 (by decide)] at h2
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq,
      stateCode_eq_two] at h1 h2
    exact conf st1 _ (by simp) hm1 hpc1 h2 fun he ↦ h1 (by rw [he])
  · -- Written, the third lane another.
    have h1 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W64 (.load 6 16 8) (.reg .r14)))) = true := hc.1
    have h2 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)))) = false := hc.2.2.2.1
    rw [hL2] at h1
    rw [hstB 2 (by decide)] at h2
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq,
      stateCode_eq_two] at h1 h2
    exact conf st1 _ (by simp) hm1 hpc1 h2 fun he ↦ h1 (by rw [he])
  · -- Written with `k`: stored again.
    have h0 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W64 (.load 6 16 8) (.reg .r14)))) = false := hc.1
    have h1 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W64 (.load 6 8 8) (.reg .rbp)))) = false := hc.2.1
    have h2 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0)
      (.cmp .eq .W64 (.load 6 0 8) (.reg .rbx)))) = false := hc.2.2.1
    rw [hL2] at h0
    rw [hL1] at h1
    rw [hL0] at h2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h0 h1 h2
    exact store st1 hm1 hpc1 fun hc' ↦ hc'.2 (word_eq h2 h1 h0)

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set

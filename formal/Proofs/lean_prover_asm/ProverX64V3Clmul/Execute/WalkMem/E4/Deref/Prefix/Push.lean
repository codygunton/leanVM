module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Read
public import ProverX64V3Clmul.Execute.WalkMem.Callees

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `read(a1)`, to the pointer

From `AtRead` at 3410 the read's walk `pRead` stores the cell's count and state and `counts`
(`read_store`); a written cell goes on to the pointer (3451). A cell not written is pushed on the
unwritten reads: `RawVec<u32>::grow_one` first if the `Vec` is full (3442, `ReadsGrowOneSpec`),
then the push (3445, `push_step`). At 3451, `AtPtr`: the `Mem` the read's, the read's word `p` in
RBP, `96(%rsp)` and R15, its count at `720(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (maxCells Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E3 (cellEx cellEx_base5 cellEx_base6 pageS_eval low16_eval
  entry_eval cell_eval page_block sub_mapped sub_noWrap sub_apart)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (state_eval page_eval stateCode_lt stateCode_eq_two)

@[expose] public section

/-- The read's word `p = read(a1)`. -/
abbrev pOf (s0 : LS) (o1 : Nat) : LeanVM.Parameters.E := (s0.mem.read (a1Of s0 o1)).1

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 o3 : Nat}
  {mode : DerefMode}

/-- **At the pointer** (3451): `PSt` with the `Mem` the read's, `a1` in range; `p`'s lanes in RBP,
`96(%rsp)` and R15, the read's count at `720(%rsp)`; R14 `a1`, RBX and R13 the entry's. -/
structure AtPtr (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (o1 o3 : Nat) (mode : DerefMode)
    (s : LS) (m : MachineData) : Prop where
  pst : PSt c s0 L m0 o3 mode s m
  lt : a1Of s0 o1 < maxCells
  mem : s.mem = mReadOf s0 o1
  rbp : reg m .rbp = BitVec.ofNat 64 (pOf s0 o1).c0.lane.toNat
  w96 : WordAt m.dmem (c.slot 96) 8 (pOf s0 o1).c1.lane.toNat
  r15 : reg m .r15 = BitVec.ofNat 64 (pOf s0 o1).c2.lane.toNat
  r1 : WordAt m.dmem (c.slot 720) 8 (s0.mem.read (a1Of s0 o1)).2.1
  r14 : reg m .r14 = BitVec.ofNat 64 (a1Of s0 o1)
  rbx : reg m .rbx = reg m0 .rbx
  r13 : reg m .r13 = reg m0 .r13

/-! ## The model's read -/

omit [Host] in
/-- The read of a cell of the `Mem` `ensure`d for it is the read of the `Mem`. -/
theorem read_of_ensure {x y : ProverAsm.Model.Execute.Mem GPow} {a : Nat} (hy : y = x.ensure a)
    (hu : a < y.used) : x.read a = y.read a := by
  unfold ProverAsm.Model.Execute.Mem.read
  rw [ensure_of_lt hu, hy]

omit [Host] in
/-- The read's word and count: the cell's. -/
theorem read_word_count {x : ProverAsm.Model.Execute.Mem GPow} {a : Nat} (hu : a < x.used) :
    (x.read a).1 = (x.cells a).word ∧ (x.read a).2.1 = (x.cells a).count := by
  unfold ProverAsm.Model.Execute.Mem.read
  rw [ensure_of_lt hu]
  exact ⟨rfl, rfl⟩

/-! ## The push -/

/-- The unwritten reads' slot `n`: the `Vec`'s pointer plus `4 n`. -/
def pushSlot (h : VecHdr) (n : Nat) : BitVec 64 := h.ptr + BitVec.ofNat 64 (4 * n)

omit [Host] in
theorem trunc32_ofNat [Kraken.Labels] {env : Env} {r : Reg64} {a : Nat}
    (h : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 (.reg r)).eval env = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.regs r)).toNat = _
  rw [h]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The push** (3445): R12 the unwritten reads' length, below the capacity; R14 `a`. At 3451,
`PSt` with `a` pushed; the frame and RBX, RBP, R13 to R15 kept. -/
theorem push_step (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (P : PSt c s0 L m0 o3 mode s st.data) (hpc : st.pc = Host.addrOf (k + 3445))
    (hlen : reg st.data .r12 = BitVec.ofNat 64 s.mem.unwrittenReads.size)
    (hlt : s.mem.unwrittenReads.size < s.hm.rd.cap.toNat) {a : Nat} (ha : a < 2 ^ 32)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 a) {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 3451) →
      PSt c s0 L m0 o3 mode
        { s with mem := { s.mem with unwrittenReads := s.mem.unwrittenReads.push a } } st'.data →
      (∀ p, InRange (c.R - 8#64) frameBytes p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      (∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc P hlen h14 cont
  subst hpc
  set x := s.mem with hx
  set n := x.unwrittenReads.size with hn
  have hon := P.on
  have H := hon.held
  have hD := H.memHeld.disj
  have hrd := H.mem.reads
  have hnwF := hon.frame_noWrap
  have hnwM : NoWrap c.ma memBytes := hon.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hcap0 : s.hm.rd.cap ≠ 0 := fun h0 ↦ by rw [h0] at hlt; simp at hlt
  have hblk : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.hm.rd.block 4 := by
    simp only [VecHdr.block, List.mem_ite_nil_left, List.mem_singleton]; exact ⟨hcap0, trivial⟩
  have hBm : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.hm.blocks x := mem_blocks_rd hblk
  have hB : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.blocks := LS.mem_blocks.1 hBm
  have hlive := H.live _ hB
  have hle : 4 * n + 4 ≤ 4 * s.hm.rd.cap.toNat := by omega
  have hfixB : ∀ r ∈ c.fixedRegs, Apart s.hm.rd.ptr (4 * s.hm.rd.cap.toNat) r.1 r.2 := by
    intro r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr _ hB).symm
  have hapBM : Apart s.hm.rd.ptr (4 * s.hm.rd.cap.toNat) c.ma memBytes :=
    hfixB (c.ma, memBytes) (by simp [Ctx.fixedRegs])
  set env := c.env m [(pushSlot s.hm.rd n, 4)] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact ⟨sub_mapped hlive.2.1 hle, sub_noWrap hlive.2.2 hle (Nat.zero_lt_succ 3)⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact sub_apart hlive.2.2 hle (Nat.zero_lt_succ 3) (hfixB r hr))
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hb5 : env.regions[5]? = some (pushSlot s.hm.rd n, 4) := rfl
  have hb2 : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hptrW : WordAt m.dmem (c.ma + BitVec.ofNat 64 32) 8 s.hm.rd.ptr.toNat := by
    have := hrd.1.2.1; rwa [BitVec.add_assoc] at this
  have hptr : env.load 2 32 8 = s.hm.rd.ptr :=
    (E3.mem_load hptrW).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hm : Match env s3445 m := hon.handler_match (by simp) (by simp) (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show BinOp.apply .add .W64 (env.load 2 32 8)
        (BinOp.apply .mul .W64 (env.regs .r12) (BitVec.ofNat 64 4)) = env.base 5 + BitVec.ofInt 64 0
      rw [Env.base_eq hb5, hptr, show env.regs .r12 = _ from hlen]
      simp only [BinOp.apply, low_W64, ext_W64, pushSlot]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega)
  obtain ⟨hw, hwl, hws, hrsp, hregs⟩ := push_leaf
  refine walk_then hpl pPush hwf ⟨trivial, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hk : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs := hm1.sameOutside_within hwf hw
  have hnwS : NoWrap (pushSlot s.hm.rd n) 4 := sub_noWrap hlive.2.2 hle (by decide)
  have hslotB : ∀ {p}, InRange (pushSlot s.hm.rd n) 4 p →
      InRange s.hm.rd.ptr (4 * s.hm.rd.cap.toNat) p := fun hp ↦
    Hints.inRange_sub (o := 4 * n) hle hp
  have m40 : ∀ {p}, InRange (c.ma + 40#64) 8 p → InRange c.ma memBytes p := fun hp ↦
    SegWalk.inRange_of_off (o := 40) (k := 8) hnwM (by decide) hp
  -- A written byte: the length's or the slot's.
  have cls : ∀ p, limW env [(2, 40, 48), (5, 0, 4)] p →
      InRange (c.ma + 40#64) 8 p ∨ InRange (pushSlot s.hm.rd n) 4 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      refine .inl ?_
      have ht : (c.ma + 40#64).toNat = c.ma.toNat + 40 :=
        E3.sub_toNat hnwM (n := 8) (by decide) (by decide)
      have hMb : memBytes = 768 := rfl
      unfold NoWrap at hnwM
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      refine .inr ?_
      have hnwS' := hnwS
      unfold NoWrap at hnwS'
      rw [Runtime.inRange_iff hnwS']; omega
  have notM : ∀ {p}, InRange (pushSlot s.hm.rd n) 4 p → ¬ InRange c.ma memBytes p := fun hp hm' ↦
    not_inRange_of_apart' hlive.2.2 hnwM hapBM (hslotB hp) hm'
  have notF : ∀ {p}, InRange (c.R - 8#64) frameBytes p → limW env [(2, 40, 48), (5, 0, 4)] p →
      False := fun hf hw' ↦ by
    rcases cls _ hw' with h7 | hc
    · exact not_inRange_of_apart' hnwF hnwM
        (hon.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide)
          rfl rfl) hf (m40 h7)
    · exact H.frame_not_block hf ⟨_, hB, hslotB hc⟩
  have hframe : ∀ p, InRange (c.R - 8#64) frameBytes p → st1.data.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hs p (notF hp)
  -- The new length and the pushed element.
  have hlenW : WordAt st1.data.dmem (c.ma + BitVec.ofNat 64 40) 8 (n + 1) :=
    Pool.Fixups.wordAt_of_write hm1 hb2 (off := 40) (by decide) hwl (by
      show BinOp.apply .add .W64 (env.regs .r12) (BitVec.ofNat 64 1) = _
      rw [show env.regs .r12 = _ from hlen]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add])
      (by have := (hrd.1.2.2.2 : n ≤ _); have := s.hm.rd.cap.isLt; omega) (by decide)
  have helt : WordAt st1.data.dmem (pushSlot s.hm.rd n + BitVec.ofNat 64 0) 4 a :=
    Pool.Fixups.wordAt_of_write hm1 hb5 (off := 0) (by decide)
      (fun i hi ↦ by simpa using hws i hi) (trunc32_ofNat (show env.regs .r14 = _ from h14) ha)
      (by omega) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at helt
  -- The `Mem`'s bytes off the length kept.
  have keepMa : ∀ {o len : Nat}, o + len ≤ memBytes → (48 ≤ o ∨ o + len ≤ 40) →
      ∀ p, InRange (c.ma + BitVec.ofNat 64 o) len p → st1.data.dmem.get? p = m.dmem.get? p :=
    fun hle hsep p hp ↦ hs p fun hw ↦ by
      rcases cls p hw with h7 | hc
      · exact SegWalk.not_both_off hnwM (o := 40) (k := 8) (by decide) hle hsep h7 hp
      · exact notM hc (SegWalk.inRange_of_off hnwM hle hp)
  have e32 : c.ma + 24#64 + 8#64 = c.ma + BitVec.ofNat 64 32 := by rw [BitVec.add_assoc]; rfl
  have e40 : c.ma + 24#64 + 16#64 = c.ma + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
  have hv : VecHdrAt st1.data.dmem (c.ma + 24#64) s.hm.rd (n + 1) := by
    refine ⟨wordAt_keep hrd.1.1 fun p hp ↦ keepMa (o := 24) (len := 8) (by decide) (.inr (by decide))
      p hp, ?_, by rw [e40]; exact hlenW, by omega⟩
    rw [e32]
    have := hrd.1.2.1
    rw [e32] at this
    exact wordAt_keep this fun p hp ↦ keepMa (o := 32) (len := 8) (by decide) (.inr (by decide)) p hp
  have hold : ∀ i (hi : i < x.unwrittenReads.size),
      WordAt st1.data.dmem (s.hm.rd.ptr + BitVec.ofNat 64 (4 * i)) 4 x.unwrittenReads[i] :=
    fun i hi ↦ wordAt_keep (hrd.2 i hi) fun p hp ↦ hs p fun hw ↦ by
      have hle' : 4 * i + 4 ≤ 4 * s.hm.rd.cap.toNat := by omega
      rcases cls p hw with h7 | hc
      · exact not_inRange_of_apart' hlive.2.2 hnwM hapBM (Hints.inRange_sub hle' hp) (m40 h7)
      · exact SegWalk.not_both_off hlive.2.2 (o := 4 * i) (k := 4) (o' := 4 * n) (k' := 4) hle' hle
          (by omega) hp hc
  have hrd' : MemReadsAt st1.data.dmem (c.ma + 24#64) s.hm.rd (x.unwrittenReads.push a) :=
    MemReadsAt.push hv hold helt
  -- The `Mem` with `a` pushed.
  have e696 : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hE : s.hm.t.mask = 0 → NoWrap s.hm.ctrl 16 ∧ BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF) :=
    fun hm0 ↦ by
      have hmask := H.mem.mem.links.hdr.mask
      rw [e696, hm0] at hmask
      obtain ⟨hnw, hbt, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact ⟨hnw, hbt⟩
  have hEall : s.hm.t.mask = 0 → ∀ r ∈ s.regions c, Apart s.hm.ctrl 16 r.1 r.2 := fun hm0 ↦ by
    have hmask := H.mem.mem.links.hdr.mask
    rw [e696, hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.2.2.2
  have inRegs : ∀ {q}, q ∈ (c.ma, memBytes) :: s.hm.blocks x → q ∈ s.regions c := fun hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
    · exact List.mem_append_right _ (LS.mem_blocks.1 hq)
  have hnw24 : NoWrap (c.ma + 24#64) 24 := sub_noWrap hnwM (o := 24) (by decide) (by decide)
  have hfull : MemFullAt st1.data.dmem c.ma s.hm { x with unwrittenReads := x.unwrittenReads.push a } :=
    MemFullAt.agree_reads H.mem hD hE (fun hm0 q hq ↦ hEall hm0 q (inRegs hq))
      (fun p _ h24 hrdB ↦ hs p fun hw ↦ by
        rcases cls p hw with h7 | hc
        · rw [← e40] at h7
          exact h24 (SegWalk.inRange_of_off (o := 16) (k := 8) hnw24 (by decide) h7)
        · exact hrdB ⟨_, hblk, hslotB hc⟩) hrd'
  have hrsp' : rspOf st1.data = c.R := by
    show st1.data.regs.get64 .rsp = c.R
    rw [hm1.regs .rsp _ hrsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have inMem : ∀ p, limW env [(2, 40, 48), (5, 0, 4)] p →
      InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := fun p hw ↦ by
    rcases cls p hw with h7 | hc
    · exact ⟨_, List.mem_cons_self, m40 h7⟩
    · exact ⟨_, List.mem_cons_of_mem _ hBm, hslotB hc⟩
  have hon' : On c { s with mem := { x with unwrittenReads := x.unwrittenReads.push a } } L st1.data :=
    On.of_mem hon hrsp' (hm1.df.trans hon.df) hk hs (fun p hw ↦ .inr (inMem p hw)) hfull rfl
      fun p hp ↦ hp.elim (keepMa (o := 728) (len := 8) (by decide) (.inl (by decide)) p)
        fun hp ↦ keepMa (o := 764) (len := 4) (by decide) (.inl (by decide)) p hp.2
  have hstep : Step c s { s with mem := { x with unwrittenReads := x.unwrittenReads.push a } } []
      m st1.data :=
    Step.of_mem hon hk hs (fun p hw ↦ by
      obtain ⟨q, hq, hpq⟩ := inMem p hw
      exact ⟨q, inRegs hq, hpq⟩) rfl
  have slotF : ∀ {o n : Nat} {p : BitVec 64}, o + 8 + n ≤ frameBytes → 0 < n →
      InRange (c.slot o) n p → InRange (c.R - 8#64) frameBytes p := fun hle hn hp ↦ by
    have := slot_range hnwF hle hn hp
    have hnw' := hnwF
    unfold NoWrap at hnw'
    rw [Runtime.inRange_iff hnw']
    omega
  refine cont st1 hpc1 ⟨P.on0, P.iter0, hon', Step.trans P.on0 hon P.step hstep,
    KeepsLocals.trans P.keeps fun p hp ↦ hframe p (local_inFrame hnwF hp),
    wordAt_keep P.count fun p hp ↦ hframe p (slotF (by decide) (by decide) hp), P.same,
    wordAt_keep P.o3 fun p hp ↦ hframe p (slotF (by decide) (by decide) hp),
    wordAt_keep P.modeByte fun p hp ↦ hframe p (slotF (by decide) (by decide) hp)⟩ hframe
    fun r hr ↦ hm1.regs r _ (hregs r hr)

omit [Host] in
/-- `cmp` for equality of two 64-bit numbers. -/
theorem eq64_apply {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) = decide (u = v) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

omit [Host] in
/-- A read's count plus one fits in 32 bits: the counts are at most `30` per step. -/
theorem count_lt {x : ProverAsm.Model.Execute.Mem GPow} {steps : Nat} (hle : x.CountsLe)
    (hc : x.counts ≤ 30 * steps) (hs : steps < ProverAsm.Model.Execute.maxSteps) (a : Nat) :
    (x.cells a).count + 1 < 2 ^ 32 := by
  have h1 := hle a
  have hms : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  omega

/-- **The read** (3410): from `AtRead`, `AtPtr` at the pointer (3451), the cell pushed on the
unwritten reads where it was not written (`grow_one` first on a full `Vec`); or a stop. -/
theorem prefix_read (hpl : Placed ExecuteMem.code k) (hgo : ReadsGrowOneSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s : LS} {st : MachineState} (h : AtRead c s0 L m0 o1 o3 mode s st.data)
    (hpc : st.pc = Host.addrOf (k + 3410)) (hcnt : (s.mem.cells (a1Of s0 o1)).count + 1 < 2 ^ 32)
    (hsz : s.mem.unwrittenReads.size < 2 ^ 59)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (hptr : ∀ st : MachineState, st.pc = Host.addrOf (k + 3451) → ∀ s,
      AtPtr c s0 L m0 o1 o3 mode s st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc h
  subst hpc
  set a := a1Of s0 o1 with ha
  have hon := h.pst.on
  have H := hon.held
  have hnwF := hon.frame_noWrap
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le h.used H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have ha32 : a < 2 ^ 32 := by have := h.lt; unfold maxCells at this; omega
  set env := c.env m (cellEx s.hm a) [5] 0 with henv
  have hwf : env.WFRo := E3.On.cell_wf hon hpg 0
  have hb5 := cellEx_base5 (c := c) (s := s) m a [5] 0
  have hb6 := cellEx_base6 (c := c) (s := s) m a [5] 0
  have h15 : env.regs .r15 = BitVec.ofNat 64 a := h.r15
  have hptr0 : env.load 2 8 8 = s.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : env.load 5 0 8 = s.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hm : Match env s3410 m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (entryOf (.un .trunc .W32 (.reg .r15))).eval _ = _ + _
        rw [hb5, hz]
        exact entry_eval hptr0 (pageS_eval h15 ha32)
      · show (cellOf 5 (.reg .r15)).eval _ = _ + _
        rw [hb6, hz]
        exact cell_eval hpgp (low16_eval h15) (Nat.mod_lt _ (by decide)))
  have hcell := H.mem.mem.pages.cell a hpg
  have hld28 : env.load 6 28 1 = BitVec.ofNat 64 (stateCode (s.mem.cells a).state) := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.state
  have hstB := state_eval hld28 (stateCode_lt _) (v := 2) (by decide)
  have hlen16 : env.load 2 16 8 = BitVec.ofNat 64 s.mem.pages := E3.mem_load (o := 16) H.mem.mem.pages.len
  have hp64 : s.mem.pages < 2 ^ 64 := by
    have := E1.wordAt_lt H.mem.mem.pages.len; simpa using this
  have hpgB := page_eval h15 ha32 hlen16 hp64
  have hrd := H.mem.reads
  have hl40 : env.load 2 40 8 = BitVec.ofNat 64 s.mem.unwrittenReads.size := by
    have := hrd.1.2.2.1
    rw [show c.ma + 24#64 + 16#64 = c.ma + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl] at this
    exact E3.mem_load this
  have hl24 : env.load 2 24 8 = BitVec.ofNat 64 s.hm.rd.cap.toNat := E3.mem_load hrd.1.1
  have hsz64 : s.mem.unwrittenReads.size < 2 ^ 64 := by
    have := hrd.1.2.2.2; have := s.hm.rd.cap.isLt; omega
  have hlenEq : SBool.eval env (.cmp .eq .W64 (.load 2 40 8) (.load 2 24 8)) =
      decide (s.mem.unwrittenReads.size = s.hm.rd.cap.toNat) := by
    show CmpOp.apply .eq .W64 (env.load 2 40 8) (env.load 2 24 8) = _
    rw [hl40, hl24, eq64_apply hsz64 s.hm.rd.cap.isLt]
  -- The read's word and count, from the `Mem` `ensure`d.
  have hre := read_of_ensure h.mem h.used
  have hwc := read_word_count h.used
  have hpw : pOf s0 o1 = (s.mem.cells a).word := (congrArg Prod.fst hre).trans hwc.1
  have hcw : (s0.mem.read a).2.1 = (s.mem.cells a).count := (congrArg (·.2.1) hre).trans hwc.2
  have slotF : ∀ {o n : Nat} {p : BitVec 64}, o + 8 + n ≤ frameBytes → 0 < n →
      InRange (c.slot o) n p → InRange (c.R - 8#64) frameBytes p := fun hle hn hp ↦ by
    have := slot_range hnwF hle hn hp
    have hnw' := hnwF
    unfold NoWrap at hnw'
    rw [Runtime.inRange_iff hnw']
    omega
  obtain ⟨L1, L2, hr12⟩ := read_leaves
  -- From the push's state at 3445, `AtPtr` at 3451.
  have fromPush : ∀ {s' : LS} {st1 : MachineState}, s'.mem = readMid s.mem a →
      (s.mem.cells a).state ≠ .written →
      PSt c s0 L m0 o3 mode s' st1.data → st1.pc = Host.addrOf (k + 3445) →
      reg st1.data .r12 = BitVec.ofNat 64 s.mem.unwrittenReads.size →
      s.mem.unwrittenReads.size < s'.hm.rd.cap.toNat →
      WordAt st1.data.dmem (c.slot 96) 8 (s.mem.cells a).word.c1.lane.toNat →
      WordAt st1.data.dmem (c.slot 720) 8 (s.mem.cells a).count →
      reg st1.data .rbp = BitVec.ofNat 64 (s.mem.cells a).word.c0.lane.toNat →
      reg st1.data .r15 = BitVec.ofNat 64 (s.mem.cells a).word.c2.lane.toNat →
      reg st1.data .r14 = BitVec.ofNat 64 a → reg st1.data .rbx = reg m0 .rbx →
      reg st1.data .r13 = reg m0 .r13 → Eventually (step1 Host.exe) R st1 := by
    intro s' st1 hs' hnw P1 hpc1 h12 hlt h96 h720 hbp h15' h14 hbx h13
    have hsz : s'.mem.unwrittenReads.size = s.mem.unwrittenReads.size := by rw [hs']; rfl
    refine push_step hpl P1 hpc1 (by rw [hsz]; exact h12) (by rw [hsz]; exact hlt) ha32 h14
      fun st2 hpc2 P2 hfr hregs ↦ hptr st2 hpc2 _ ⟨P2, h.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show { s'.mem with unwrittenReads := s'.mem.unwrittenReads.push a } = (s0.mem.read a).2.2
      rw [hre, read_eq_readMid h.used, ite_eq_right (show ¬ (s.mem.cells (a1Of s0 o1)).state = .written
        from hnw), hs']
      rfl
    · rw [hpw, hregs .rbp (by simp)]; exact hbp
    · rw [hpw]; exact wordAt_keep h96 fun p hp ↦ hfr p (slotF (by decide) (by decide) hp)
    · rw [hpw, hregs .r15 (by simp)]; exact h15'
    · rw [hcw]; exact wordAt_keep h720 fun p hp ↦ hfr p (slotF (by decide) (by decide) hp)
    · rw [hregs .r14 (by simp)]; exact h14
    · rw [hregs .rbx (by simp)]; exact hbx
    · rw [hregs .r13 (by simp)]; exact h13
  have hnotW : SBool.eval env (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)) = false →
      (s.mem.cells a).state ≠ .written := fun h1 hw ↦ by
    rw [hstB] at h1
    exact absurd ((stateCode_eq_two _).2 hw) (of_decide_eq_false h1)
  have hszle : s.mem.unwrittenReads.size ≤ s.hm.rd.cap.toNat := hrd.1.2.2.2
  refine walk_then hpl pRead hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- The page past the table: excluded.
    have h1 : (!(SBool.eval env (.cmp .ult .W64
      (.bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)) (.load 2 16 8)))) = true := hc.1
    rw [hpgB] at h1
    simp at h1
    omega
  · -- Written: on to the pointer.
    have h1 : SBool.eval env (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)) = true :=
      hc.1
    rw [hstB] at h1
    have hw : (s.mem.cells a).state = .written := (stateCode_eq_two _).1 (of_decide_eq_true h1)
    obtain ⟨P, h96, h720, hbp, h15', hkeep⟩ := read_store h hcnt L1 hm1
    refine hptr st1 hpc1 _ ⟨P, h.lt, ?_, by rw [hpw]; exact hbp, by rw [hpw]; exact h96,
      by rw [hpw]; exact h15', by rw [hcw]; exact h720, (hkeep .r14 (by simp)).trans h.r14,
      (hkeep .rbx (by simp)).trans h.rbx, (hkeep .r13 (by simp)).trans h.r13⟩
    show readMid s.mem a = (s0.mem.read a).2.2
    rw [hre, read_eq_readMid h.used]
    rw [ite_eq_left (show (s.mem.cells (a1Of s0 o1)).state = .written from hw)]
    rfl
  · -- Not written, the `Vec` not full: the push.
    have hnw := hnotW hc.2.1
    have hne : (!SBool.eval env (.cmp .eq .W64 (.load 2 40 8) (.load 2 24 8))) = true := hc.1
    rw [hlenEq] at hne
    have hne' : s.mem.unwrittenReads.size ≠ s.hm.rd.cap.toNat := by simpa using hne
    obtain ⟨P, h96, h720, hbp, h15', hkeep⟩ := read_store h hcnt L2 hm1
    exact fromPush rfl hnw P hpc1
      ((hm1.regs .r12 _ hr12).trans hl40) (show _ < s.hm.rd.cap.toNat by omega) h96 h720 hbp h15'
      ((hkeep .r14 (by simp)).trans h.r14) ((hkeep .rbx (by simp)).trans h.rbx)
      ((hkeep .r13 (by simp)).trans h.r13)
  · -- Not written, the `Vec` full: `grow_one`, then the push.
    have hnw := hnotW hc.2.1
    have he : (!SBool.eval env (.cmp .eq .W64 (.load 2 40 8) (.load 2 24 8))) = false := hc.1
    rw [hlenEq] at he
    have he' : s.mem.unwrittenReads.size = s.hm.rd.cap.toNat := by simpa using he
    obtain ⟨P, h96, h720, hbp, h15', hkeep⟩ := read_store h hcnt L2 hm1
    have h12 : reg st1.data .r12 = BitVec.ofNat 64 s.mem.unwrittenReads.size :=
      (hm1.regs .r12 _ hr12).trans hl40
    obtain ⟨gw, gfree, grsp, grdi, gregs⟩ := go_leaf
    set env1 := c.env st1.data [] [] (Host.addrOf (k + 3445)).toBitVec with henv1
    have hwf1 : env1.WFRo := P.on.env_wf (by simp) (by simp) (by simp)
    have hm1' : Match env1 sNone st1.data :=
      P.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    refine walk_then hpl pGO hwf1 ⟨rfl, trivial⟩ hpc1 hm1' ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    have hb2 : env1.regions[2]? = some (c.ma, memBytes) := rfl
    have hrdi : reg st2.data .rdi = c.ma + 24#64 := by
      show st2.data.regs.get64 .rdi = _
      rw [hm2.regs .rdi _ grdi]
      exact eval_ptr hb2 24
    have hr2 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st2.data r = reg st1.data r :=
      fun r hr ↦ hm2.regs r _ (gregs r hr)
    refine P.memCall hwf1 hm2 grsp gw hpc2
      ((hgo s.σ s.hm (readMid s.mem a) s.tb c.ma).at _)
      (fun hP ↦ ⟨hP, hrdi, he', hsz⟩)
      (x' := readMid s.mem a) (fun m' hQ ↦ hQ) hbaby (fun _ h ↦ hstop _ (.inl h))
      fun st3 hpc3 σ' hm' tb' P3 hret hsv hfr ↦ ?_
    have hr3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st3.data r = reg st1.data r :=
      fun r hr ↦ (hsv.1 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
        (hr2 r hr)
    have wk : ∀ {o v : Nat}, o + 8 + 8 ≤ frameBytes → WordAt st1.data.dmem (c.slot o) 8 v →
        WordAt st3.data.dmem (c.slot o) 8 v := fun hle hw' ↦
      wordAt_keep hw' fun p hp ↦ hfr p (E3.slot_above hnwF hle (by decide) hp)
    exact fromPush rfl hnw P3 hpc3 ((hr3 .r12 (by simp)).trans h12) hret
      (wk (by decide) h96) (wk (by decide) h720) ((hr3 .rbp (by simp)).trans hbp)
      ((hr3 .r15 (by simp)).trans h15') ((hr3 .r14 (by simp)).trans ((hkeep .r14 (by simp)).trans h.r14))
      ((hr3 .rbx (by simp)).trans ((hkeep .rbx (by simp)).trans h.rbx))
      ((hr3 .r13 (by simp)).trans ((hkeep .r13 (by simp)).trans h.r13))

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref

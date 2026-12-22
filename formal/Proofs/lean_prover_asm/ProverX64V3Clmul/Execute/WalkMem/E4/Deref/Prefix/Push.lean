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
      fun p hp ↦ keepMa (o := 728) (len := 8) (by decide) (.inl (by decide)) p hp
  have hstep : Step c s { s with mem := { x with unwrittenReads := x.unwrittenReads.push a } } []
      m st1.data :=
    E3.Set.Step.of_mem hon hk hs (fun p hw ↦ by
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

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref

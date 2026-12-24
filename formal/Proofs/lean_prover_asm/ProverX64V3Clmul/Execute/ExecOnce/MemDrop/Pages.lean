module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Call

/-!
# `drop_glue::<Mem>` (x86-64): the pages and the page table's buffer

A call of the drop (`Cx`): `Run`'s precondition and the prologue's state, the `Mem` in full at RDI
(`MemFullAt`), `free`'s contract. Its environments (`ME`): region 0 the frame, then the block's.

- `Cx.mword`: a word of the `Mem` at a state of the run, its entry value;
- `Cx.pages`: from `b2` with pages `0` to `i - 1` freed, the rest of the pages freed, at `b4`;
- `Cx.pt`: from `b4`, the page table's buffer freed if its capacity is not `0`, at `b6`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list)
open ProverX64V3Clmul.Execute.ExecuteMemMem
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes pageRegs pageBytes)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A block's environment: region 0 the drop's frame, then `rest`. -/
abbrev ME [Kraken.Labels] (m0 m : MachineData) (rest : List Blk) (ret : BitVec 64 := 0) : Env :=
  Env.ofMachine m (frm mF m0 :: rest) (fun _ ↦ 0) ret

/-- **A call of the drop**, after its prologue (at `mp`): `Run`'s precondition, the prologue, every
block given back of positive size, the code placed, `free`'s contract with `Sf ≤ S` bytes of stack,
the `Mem` at RDI in full. -/
structure Cx [Host] (k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (hm : MemHdrs)
    (y : Mem GPow) (m0 mp : MachineData) : Prop where
  V : Pre mF rt S σ [(reg m0 .rdi, memBytes)] (memFree hm y) m0
  P : Pushed mF rt S σ m0 mp
  pos : ∀ b ∈ memFree hm y, 0 < b.2
  hp : Placed code k
  hdk : DfKept
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  full : MemFullAt m0.dmem (reg m0 .rdi) hm y

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
  {m0 mp : MachineData}

theorem pageRegs_succ (pg : Nat → BitVec 64) (i : Nat) :
    pageRegs pg (i + 1) = pageRegs pg i ++ [(pg i, pageBytes)] := by
  simp [pageRegs, List.range_succ]

theorem pageRegs_prefix (pg : Nat → BitVec 64) {i j : Nat} (h : i ≤ j) :
    pageRegs pg i <+: pageRegs pg j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [pageRegs_succ]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem eval_ptr8 [Kraken.Labels] (m0 m : MachineData) (rest : List Blk) (ret : BitVec 64) :
    (Sym.ptr 0 8).eval (ME m0 m rest ret) = rspOf m0 - BitVec.ofNat 64 mF.P :=
  Shim.Drop.frm8

/-- A register of the registers-only start state is its atom. -/
theorem init_reg (r : Reg64) : (Sym.init []).reg r = some (.reg r) := by cases r <;> rfl

theorem ofNat_inj64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

section
variable (C : Cx k rt S Sf σ hm y m0 mp)
include C

/-- The `Mem`'s address. -/
abbrev Cx.a (_ : Cx k rt S Sf σ hm y m0 mp) : BitVec 64 := reg m0 .rdi

theorem Cx.mem_obj : (C.a, memBytes) ∈ [(reg m0 .rdi, memBytes)] := List.mem_singleton_self _

theorem Cx.mnw : NoWrap C.a memBytes := (C.V.obj _ C.mem_obj).2.1

/-- **A word of the `Mem`** keeps its entry value along the run. -/
theorem Cx.mword {d : List Blk} {st : MachineState}
    (B : Tail mF rt S σ (memFree hm y) m0 mp d st) {off n : Nat} (h : off + n ≤ memBytes)
    (hn : 0 < n) :
    wordOf st.data.dmem (C.a + BitVec.ofNat 64 off) n = wordOf m0.dmem (C.a + BitVec.ofNat 64 off) n :=
  B.wordOf_obj C.V C.P C.mem_obj (within_add C.mnw h hn)

/-- A load of the `Mem`'s word, in an environment whose region 1 is the `Mem`. -/
theorem Cx.mload {d : List Blk} {st : MachineState}
    (B : Tail mF rt S σ (memFree hm y) m0 mp d st) {env : Env} (henv : env.mem0 = st.data.dmem)
    (hb : env.base 1 = C.a) {off : Nat} (h : off + 8 ≤ memBytes) {v : Nat}
    (hw : WordAt m0.dmem (C.a + BitVec.ofNat 64 off) 8 v) : env.load 1 off 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, henv, hb, C.mword B h (by decide), hw.2]

/-- A block of the drop's, at the entry: live, mapped, not wrapping, positive. -/
theorem Cx.blk {b : Blk} (hb : b ∈ memFree hm y) :
    b ∈ σ.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 :=
  let h := C.V.blk hb; ⟨h.1, h.2.1, h.2.2, C.pos b hb⟩

/-- The page table's header: its capacity and buffer, the pages' count, and the pages. -/
theorem Cx.ptHdr : WordAt m0.dmem C.a 8 hm.pt.cap.toNat ∧
    WordAt m0.dmem (C.a + 8#64) 8 hm.pt.ptr.toNat ∧ WordAt m0.dmem (C.a + 16#64) 8 y.pages ∧
    y.pages ≤ hm.pt.cap.toNat ∧
    ∀ i < y.pages, WordAt m0.dmem (hm.pt.ptr + BitVec.ofNat 64 (8 * i)) 8 (hm.pg i).toNat :=
  let h := C.full.mem.pages
  ⟨h.hdr.1, h.hdr.2, h.len, h.le, h.ptr⟩

/-- The page table's buffer, with pages: a block of the drop's, after the pages. -/
theorem Cx.ptBlk (hn : 0 < y.pages) :
    hm.pt.block 8 = [(hm.pt.ptr, 8 * hm.pt.cap.toNat)] ∧ (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ memFree hm y ∧
      ∀ i ≤ y.pages, (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∉ pageRegs hm.pg i := by
  have hle := C.ptHdr.2.2.2.1
  have hc : hm.pt.cap ≠ 0 := fun h ↦ by rw [h] at hle; simp at hle; omega
  have hb : hm.pt.block 8 = [(hm.pt.ptr, 8 * hm.pt.cap.toNat)] := by
    unfold VecHdr.block
    split
    · contradiction
    · rfl
  have hmem : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ memFree hm y := by
    unfold memFree; rw [hb]; simp
  refine ⟨hb, hmem, fun i hi hin ↦ ?_⟩
  have hnd := C.V.nodup
  unfold memFree at hnd
  rw [hb] at hnd
  simp only [List.append_assoc, List.nodup_append, List.mem_append, List.mem_cons] at hnd
  exact hnd.2.2 _ ((pageRegs_prefix hm.pg hi).subset hin) _ (.inl (.inl rfl)) rfl

/-- At `b2`, page `i`'s loop body: pages `0` to `i - 1` given back, R12 `i`, R13 `free`, R14 the
page table's buffer, R15 the pages' count, RBX the `Mem`. -/
structure PL (C : Cx k rt S Sf σ hm y m0 mp) (i : Nat) (st : MachineState) : Prop where
  T : Tail mF rt S σ (memFree hm y) m0 mp (pageRegs hm.pg i) st
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i
  r13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec
  r14 : st.data.regs.get64 .r14 = hm.pt.ptr
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 y.pages
  rbx : st.data.regs.get64 .rbx = C.a
  lt : i < y.pages
  pc : st.pc = Host.addrOf (k + b2Offset)

/-- At `b4`, the pages given back: R14 the page table's buffer, RBX the `Mem`. -/
structure AtPt (C : Cx k rt S Sf σ hm y m0 mp) (st : MachineState) : Prop where
  T : Tail mF rt S σ (memFree hm y) m0 mp (pageRegs hm.pg y.pages) st
  r14 : st.data.regs.get64 .r14 = hm.pt.ptr
  rbx : st.data.regs.get64 .rbx = C.a
  pc : st.pc = Host.addrOf (k + b4Offset)

/-- **Page `i`'s body** (`b2`, `b3`): the page freed; the next page's body, or `b4`. -/
theorem Cx.page_step {i : Nat} {st : MachineState} (L : PL C i st) {R : MachineState → Prop}
    (next : ∀ st', PL C (i + 1) st' → Eventually (step1 Host.exe) R st')
    (done : ∀ st', AtPt C st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hn : 0 < y.pages := by have := L.lt; omega
  obtain ⟨hblk, hptm, hptn⟩ := C.ptBlk hn
  obtain ⟨-, -, -, hle, hpg⟩ := C.ptHdr
  have hptB := C.blk hptm
  have hcap : y.pages ≤ hm.pt.cap.toNat := hle
  have hwin : Within (hm.pt.ptr + BitVec.ofNat 64 (8 * i)) 8 hm.pt.ptr (8 * hm.pt.cap.toNat) :=
    within_add hptB.2.2.1 (by have := L.lt; omega) (by decide)
  set env := ME m0 st.data [(hm.pt.ptr + BitVec.ofNat 64 (8 * i), 8)]
    (Host.addrOf (k + b2Offset + b2.length)).toBitVec with henv
  have hk : Kept m0.dmem st.data.dmem := L.T.kept C.P
  have hwf : env.WF := by
    refine wf_of_list (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨C.V.frm_mapped hk, C.V.frm_noWrap⟩
      · exact (C.V.area_blk hk hptm hwin (by decide)).1
    · exact List.pairwise_pair.mpr (C.V.area_blk hk hptm hwin (by decide)).2
  have hM : Match env pS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · exact L.T.rsp.trans (eval_ptr8 _ _ _ _).symm
    · show st.data.regs.get64 .r13 = (Sym.label "free").eval env
      rw [L.r13]; rfl
    · show pageAddr.eval env = env.base 1 + BitVec.ofInt 64 0
      rw [pageAddr_eq]
      show st.data.regs.get64 .r14 + st.data.regs.get64 .r12 * BitVec.ofNat 64 8 = _
      rw [L.r14, L.r12, show env.base 1 = hm.pt.ptr + BitVec.ofNat 64 (8 * i) from rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.ofNat_mul, BitVec.mul_comm]
  have hdv : (Sym.load 1 0 8).eval env = (hm.pg i, pageBytes).1 := by
    show env.load 1 0 8 = hm.pg i
    have hbd : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∉ pageRegs hm.pg i := hptn i (by have := L.lt; omega)
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show env.mem0 = st.data.dmem from rfl,
      show env.base 1 = hm.pt.ptr + BitVec.ofNat 64 (8 * i) from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      L.T.wordOf_blk C.V C.P hptm hbd hwin, (hpg i L.lt).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpfx : pageRegs hm.pg i ++ [(hm.pg i, pageBytes)] <+: memFree hm y := by
    rw [← pageRegs_succ]
    exact (pageRegs_prefix hm.pg L.lt).trans (by unfold memFree; simp [List.append_assoc])
  refine Tail.callReg C.V C.P C.hdk C.hSf C.hfree L.T (env := env)
    (b2_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q2_exit ▸ q2.run) hwf rfl hM rfl rfl q2_mem
    q2_regs.1 q2_regs.2.1 hdv L.pc (r := []) (by simpa using hpfx) fun st3 T3 hpc3 hreg3 _ ↦ ?_
  rw [← pageRegs_succ] at T3
  have r12 : st3.data.regs.get64 .r12 = BitVec.ofNat 64 (i + 1) := by
    rw [hreg3 .r12 rfl _ q2_regs.2.2]
    show st.data.regs.get64 .r12 + BitVec.ofNat 64 1 = _
    rw [L.r12, BitVec.ofNat_add]
  have hkp : ∀ r ∈ [Reg64.rbx, .r14, .r15], st3.data.regs.get64 r = st.data.regs.get64 r := by
    intro r hr
    have hcs : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    rw [hreg3 r hcs _ (q2_keep.1 r hr)]
    rfl
  have r13 : st3.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec := by
    rw [hreg3 .r13 rfl _ q2_keep.2]; rfl
  rw [Nat.add_assoc, b2_next] at hpc3
  -- `b3`: the next page, or `b4`.
  have hm3 := match_nil st3.data 0
  refine T3.test C.hdk (b3_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q3_exit ▸ q3.run)
    (Env.wf_nil _) hm3 rfl q3_mem ⟨q3_regs .rsp (by simp), rfl⟩ hpc3 fun st4 T4 hm4 _ hpc4 ↦ ?_
  have hk4 : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15], st4.data.regs.get64 r = st3.data.regs.get64 r :=
    fun r hr ↦ reg_kept hm3 hm4 ((q3_regs r hr).trans (init_reg r).symm) (by rw [init_reg]; rfl)
  have hlt : y.pages < 2 ^ 64 := Nat.lt_of_le_of_lt hcap hm.pt.cap.isLt
  have hc : (SBool.not (.cmp .eq .W64 (.reg .r15) (.reg .r12))).eval (Env.ofMachine st3.data [] (fun _ ↦ 0) 0) =
      !decide (y.pages = i + 1) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine_regs]
    rw [(hkp .r15 (by simp)).trans L.r15, r12]
    by_cases h : y.pages = i + 1
    · simp [h]
    · simp [h, ofNat_inj64 hlt (show i + 1 < 2 ^ 64 by have := L.lt; omega)]
  rw [hc] at hpc4
  by_cases h : y.pages = i + 1
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
      b3_next] at hpc4
    exact done st4 ⟨h ▸ T4, (hk4 .r14 (by simp)).trans ((hkp .r14 (by simp)).trans L.r14),
      (hk4 .rbx (by simp)).trans ((hkp .rbx (by simp)).trans L.rbx), hpc4⟩
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte, C.hp.label label_2_at, label_2_eq] at hpc4
    exact next st4 ⟨T4, (hk4 .r12 (by simp)).trans r12, (hk4 .r13 (by simp)).trans r13,
      (hk4 .r14 (by simp)).trans ((hkp .r14 (by simp)).trans L.r14),
      (hk4 .r15 (by simp)).trans ((hkp .r15 (by simp)).trans L.r15),
      (hk4 .rbx (by simp)).trans ((hkp .rbx (by simp)).trans L.rbx), by have := L.lt; omega, hpc4⟩

/-- **The pages**, from page `i`'s body to `b4`. -/
theorem Cx.pages : ∀ fuel i (st : MachineState), y.pages - i = fuel → PL C i st →
    ∀ {R : MachineState → Prop}, (∀ st', AtPt C st' → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := by
  intro fuel
  induction fuel with
  | zero => intro i st h L; have := L.lt; omega
  | succ fuel ih =>
    intro i st h L R done
    exact C.page_step L (fun st' L' ↦ ih (i + 1) st' (by omega) L' done) done

end

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop

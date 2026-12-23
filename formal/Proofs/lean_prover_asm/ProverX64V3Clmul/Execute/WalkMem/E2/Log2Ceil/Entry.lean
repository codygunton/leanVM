module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.HeapSpec
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Heap
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get

/-!
# `walk::<Mem>`'s `Log2Ceil` handler (x86-64): the entry and `bits_base`

From the handler's entry (`.LBB484_183`, 1086) in `HintPre`, `wEnt` takes `bits_base`'s branch: a
frame run past `MAX_CELLS` (7094, `fault_exit_at`), or within (its base to slot `1352`, then the
word's loop's setup 1241 or, `nbits = 0`, `cl`'s block 1116); a heap run's cell past `MAX_CELLS`
(7094), or `heap_base::<Mem>`'s call (`MemHeapBaseSpec`, back at 1100), whose walk `w1100` takes
its error (7510), the run past `MAX_CELLS` (7094), or the base `k` (1241 or 1116). `bits_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec u32Arg)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells heapBase bitsBase)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec heapMem)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (errTagC_eval local_off144 gtC gtC_eval
  bitsBase_stack bitsBase_heap_ge bitsBase_heap_lt EndAt trunc_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (keeps reg_of_keeps)

@[expose] public section

/-! ## The states -/

/-- **The loop at `s1`**, from the entry `m` at `s`: a `Step` from `m`, the locals kept, the run
and the rest of `s`, the hint `h` at slot `96`. -/
def Inv [Host] (c : Ctx) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64) (s1 : LS)
    (d : MachineData) : Prop :=
  On c s1 L d ∧ Step c s s1 [] m d ∧ KeepsLocals c true m d ∧ s1.r = s.r ∧ Same s s1 ∧
    WordAt d.dmem (c.slot 96) 8 h.toNat

/-- **What the word's loop and `cl`'s block keep**: `Inv` at a state `s1` holding `x0`
(`bits_base`'s `Mem`), RBP the `Mem`. -/
def Kept [Host] (c : Ctx) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow) (h : BitVec 64)
    (d : MachineData) : Prop :=
  ∃ s1 : LS, s1.mem = x0 ∧ Inv c s L m h s1 d ∧ reg d .rbp = c.ma

/-- **At the word's loop's setup** (`.LBB484_204`, 1241): RAX the base `b`, RBX `nb`. -/
def AtSetup [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow)
    (h : BitVec 64) (b nb : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1241) ∧ Kept c s L m x0 h st.data ∧
    reg st.data .rax = BitVec.ofNat 64 b ∧ reg st.data .rbx = BitVec.ofNat 64 nb

/-- **At `cl`'s block** (`.LBB484_190`, 1116): the word of the `nb` cells' bits from `b`
(`bitsWord`) in RDX (low) and RAX (high), R14 the hint. -/
def AtTail [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow)
    (h : BitVec 64) (b nb : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1116) ∧ Kept c s L m x0 h st.data ∧
    reg st.data .rdx = BitVec.ofNat 64 (bitsWord x0 b nb % 2 ^ 64) ∧
    reg st.data .rax = BitVec.ofNat 64 (bitsWord x0 b nb / 2 ^ 64) ∧ reg st.data .r14 = h

/-- **Past `bits_base`** of `nb` cells: the word's loop's setup (`nb ≠ 0`) or `cl`'s block with
`bits_base`'s base and `Mem`, the handler's end with `bits_base` failing, or a stop. -/
def BitsOut [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (bits : Exec.BitsDest)
    (nb : Nat) (h : BitVec 64) (st : MachineState) : Prop :=
  (∃ b x0, bitsBase s.mem s.r.fp bits nb = .ok (b, x0) ∧
    ((nb ≠ 0 ∧ AtSetup c k s L m x0 h b nb st) ∨ AtTail c k s L m x0 h b nb st)) ∨
    (∃ f, bitsBase s.mem s.r.fp bits nb = .error f ∧ EndAt c k s L m (.error f) st) ∨
    AtStop st

/-! ## The tests -/

section
variable [Kraken.Labels] {env : Env}

theorem stackL_eval {t : Nat} (ht : env.load 5 16 4 = BitVec.ofNat 64 t)
    (htl : t < 2 ^ 32) : stackL.eval env = !decide (t = 1) := by
  show (!CmpOp.apply .eq .W32 (env.load 5 16 4) (BitVec.ofNat 64 1)) = _
  rw [ht]
  congr 1
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h1 : t = 1
  · subst h1; decide
  · rw [beq_eq_false_iff_ne.mpr, decide_eq_false h1]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := t) (by omega)] at this
    exact h1 this

theorem zeroNC_eval {nb : Nat} (h : env.load 5 8 4 = BitVec.ofNat 64 nb) (hl : nb < 2 ^ 32) :
    zeroNC.eval env = decide (nb = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 5 8 4) (env.load 5 8 4))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h0 : nb = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

end

/-! ## The entry -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- The `Mem`'s pointer (region `2`). -/
theorem ptr2_eval {d : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    (Sym.ptr 2 0).eval (c.env d ex ro ret) = c.ma :=
  (eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans (BitVec.add_zero _)

/-- **`heap_base::<Mem>`'s call and `w1100`**: from the entry's call leaf (`wEnt.S4`, the cell
`fp + ptr` below `MAX_CELLS`), `BitsOut`. -/
theorem heap_call (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewSpec c.rt c.S)
    (hH : MemHeapBaseSpec c.rt c.S) (hbaby : BabyBlocksPos) {ptr dst nbits floor : Nat}
    (H : HintPre c s L i n hp sp (.log2Ceil (.heap ptr) dst nbits floor) sid m)
    (hlt : s.r.fp + ptr < maxCells) {st1 : MachineState}
    (hm1 : Match (c.env m (hintEx hp i) [5] (Host.addrOf (k + 1100)).toBitVec) wEnt.S4 st1.data)
    (hpc1 : Stop.Ok (c.env m (hintEx hp i) [5] (Host.addrOf (k + 1100)).toBitVec) k st1
      (.call "_RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute9heap_baseNtB2_3MemEB6_"
        1100)) :
    Eventually (step1 Host.exe) (BitsOut c k s L m (.heap ptr) nbits (hintAt hp i)) st1 := by
  have hF : log2CeilFields m.dmem (hintAt hp i) (.heap ptr) dst nbits floor := H.hint.1
  have hnw := H.on.frame_noWrap
  have hnLt : nbits < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set env1 := c.env m (hintEx hp i) [5] (Host.addrOf (k + 1100)).toBitVec with henv1
  have hwf1 : env1.WFRo := H.entry_wf _
  have hb15 : env1.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb10 : env1.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hNb : env1.load 5 8 4 = BitVec.ofNat 64 nbits := load_of_wordAt (Env.base_eq hb15) hF.2.1
  have hOff : env1.load 5 20 4 = BitVec.ofNat 64 ptr := load_of_wordAt (Env.base_eq hb15)
    (by have := hF.2.2.2.2; rw [BitVec.add_assoc] at this; exact this)
  have hFp : env1.load 0 56 8 = BitVec.ofNat 64 s.r.fp := E3.slot_load (o := 48) H.iter.2.2.2.2.1
  have hcellE : fpOffS.eval env1 = BitVec.ofNat 64 (s.r.fp + ptr) := add_eval hFp hOff
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hwwB, hffB, hrspB, hrdiB, hrsiB, hrdxB, hrbxB, hr14B⟩ :=
    ent_leaf
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrspB]
    have := eval_ptr hb10 0
    simpa using this
  have hrdi1 : reg st1.data .rdi = c.slot 144 := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hrdiB, ← slot_eq c 144]
    exact eval_ptr hb10 152
  have hrsi1 : reg st1.data .rsi = c.ma := (hm1.regs .rsi _ hrsiB).trans ptr2_eval
  have hu32 : u32Arg st1.data .rdx = s.r.fp + ptr := by
    unfold u32Arg
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdxB, hcellE, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    unfold maxCells at hlt
    omega
  obtain ⟨hk1, hs1, hW1, -⟩ := H.on.leafW hwf1 hm1 hwwB hffB
  have hout := H.on.outArgs (o := 144) (n := 48) hrsp1 hk1 hs1 (fun p hp ↦ (hW1 p hp).2.1)
    (by decide) (by decide)
  have hWc : ∀ p, InRange (c.slot 144) 48 p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := fun p hp ↦ by
    have b := slot_range hnw (o := 144) (n := 48) (by decide) (by decide) hp
    exact H.on.range_free (lo := 152) (hi := 200) (by decide) ⟨by omega, by omega⟩
  have hstop : ∀ st, AtStop st →
      Eventually (step1 Host.exe) (BitsOut c k s L m (.heap ptr) nbits (hintAt hp i)) st :=
    fun st h ↦ .done _ (.inr (.inr h))
  have hrbx' : reg st1.data .rbx = BitVec.ofNat 64 nbits := (hm1.regs .rbx _ hrbxB).trans hNb
  have hst0 : Step c s s [] m m := Step.of_fixed H.on (fun p hp ↦ hp) (W := fun _ ↦ False)
    (fun p _ ↦ rfl) (fun _ hp ↦ hp.elim)
  have kl0 : KeepsLocals c true m m := fun _ _ ↦ rfl
  -- After the call: the walk `w1100` from 1100.
  have after : ∀ {x' : Mem GPow} (R : MemHdrs → MachineData → Prop),
      (∀ (st2 : MachineState), st2.pc = Host.addrOf (k + 1100) →
        ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
        On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
        Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } [] m st2.data →
        R hm' st2.data → KeepsLocals c true m st1.data → Saved st1.data st2.data →
        (∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) 48 p →
          st2.data.dmem.get? p = st1.data.dmem.get? p) →
        Eventually (step1 Host.exe) (BitsOut c k s L m (.heap ptr) nbits (hintAt hp i)) st2) →
      (∀ m', (match heapBase s.mem (s.r.fp + ptr) with
          | .ok (kk, x') => MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x'
              (InRange (c.slot 144) 48) []
              (fun _ m' ↦ WordAt m'.dmem (c.slot 144) 4 (2 ^ 32 - 1) ∧
                WordAt m'.dmem (c.slot 144 + 4#64) 4 kk) st1.data m'
          | .error _ => MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb
              (heapMem s.mem (s.r.fp + ptr))
              (InRange (c.slot 144) 48) [] (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 144) 4 ft ∧
                ft ≠ 5 ∧ ft ≠ 2 ^ 32 - 1) st1.data m') →
        MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (InRange (c.slot 144) 48) [] R
          st1.data m') →
      Eventually (step1 Host.exe) (BitsOut c k s L m (.heap ptr) nbits (hintAt hp i)) st1 := by
    intro x' R cont hQ
    refine H.on.memCall_leaf hwf1 hm1 hrspB hwwB hffB hpc1 (hH s.σ s.hm s.mem s.tb)
      (fun hP ↦ ⟨by rw [hrsi1]; exact hP, by rw [hrsi1, hrdi1]; exact hout,
        H.on.unwrittenOk hrsp1 hk1 hs1 (fun p hp ↦ (hW1 p hp).2.1) (o := 144) (by decide) hrdi1⟩)
      (ret' := fun x'' eb hm'' m'' ↦ x'' = x' ∧ eb = [] ∧ R hm'' m'')
      (fun m' hq ↦ ⟨x', [], (hQ m' (by
        dsimp only at hq
        rw [hu32, hrsi1, hrdi1] at hq
        exact hq)).ret_mono fun _ _ hR ↦ ⟨rfl, rfl, hR⟩⟩)
      hWc hbaby hstop fun st2 hpc2 x'' eb σ' hm' tb' hon2 hstep2 ⟨hx, heb, hret⟩ hkeep hsv hfr _ ↦ by
        subst hx heb
        exact cont st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr
  -- What every return gives: the loop at `s2`, the hint, `w1100`'s start.
  have common : ∀ {x' : Mem GPow} (st2 : MachineState) (σ' : RtState) (hm' : MemHdrs)
      (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } [] m st2.data →
      KeepsLocals c true m st1.data → Saved st1.data st2.data →
      (∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) 48 p →
        st2.data.dmem.get? p = st1.data.dmem.get? p) →
      KeepsLocals c true m st2.data ∧
        WordAt st2.data.dmem (c.slot 96) 8 (hintAt hp i).toNat ∧
        Match (c.env st2.data (hintEx hp i) [5] 0) BitDecompose.sHint st2.data ∧
        (c.env st2.data (hintEx hp i) [5] 0).WFRo ∧
        (c.env st2.data (hintEx hp i) [5] 0).load 5 8 4 = BitVec.ofNat 64 nbits ∧
        reg st2.data .rbx = BitVec.ofNat 64 nbits := by
    intro x' st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
    have hb25 : (c.env st2.data (hintEx hp i) [5] 0).regions[5]? = some (hintAt hp i, 40) := rfl
    have h96 : WordAt st1.data.dmem (c.slot 96) 8 (hintAt hp i).toNat :=
      H.on.slot_kept hwf1 hm1 hwwB (by simp) (by decide) (by decide) (by simp) H.w96
    refine ⟨hkeep.trans fun p hp ↦ hfr p (E3.local_above hnw hp) (local_off144 hnw hp),
      wordAt_keep h96 fun p hp ↦ hfr p (E3.slot_above hnw (by decide) (by decide) hp) fun h' ↦ by
        have a := slot_range hnw (o := 96) (n := 8) (by decide) (by decide) hp
        have b := slot_range hnw (o := 144) (n := 48) (by decide) (by decide) h'
        omega, ?_, hon2.env_wf_ro (H.ex_ok hstep2 hon2) (fun j hj ↦ by
          simp [hintEx] at hj; subst hj; simp),
      load_of_wordAt (Env.base_eq hb25) (H.word_kept hstep2 hon2 hF.2.1 (by decide)),
      (hsv.1 .rbx rfl).trans hrbx'⟩
    refine hon2.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine ((hsv.1 .r14 rfl).trans ?_).trans ((eval_ptr hb25 0).trans (BitVec.add_zero _)).symm
    exact (hm1.regs .r14 _ hr14B).trans ((eval_ptr hb15 0).trans (BitVec.add_zero _))
  obtain ⟨hm7510, hrsp7510, hrax7510, hm7094, hrsp7094, hS23, hax2, hbx2, hax3, hdx3⟩ :=
    w1100_leaf
  have hslot148 : c.slot 144 + 4#64 = c.slot 148 := by
    unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
  rcases hhb : heapBase s.mem (s.r.fp + ptr) with e | ⟨kk, y⟩
  · -- `heap_base` failed: its tag, then the error exit.
    have hbb : bitsBase s.mem s.r.fp (.heap ptr) nbits = .error e := by
      rw [bitsBase_heap_lt _ _ hlt, hhb]
    refine after (x' := heapMem s.mem (s.r.fp + ptr))
      (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 144) 4 ft ∧ ft ≠ 5 ∧ ft ≠ 2 ^ 32 - 1)
      (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr ↦ ?_)
      (fun m' hq ↦ by rw [hhb] at hq; exact hq)
    obtain ⟨kl2, -, hm2, hwf2, -, -⟩ := common st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
    obtain ⟨ft, hft, hft5, hftn⟩ := hret
    have hftl : ft < 2 ^ 32 := by have := lt_of_wordAt hft; simpa using this
    have htag : (c.env st2.data (hintEx hp i) [5] 0).load 0 152 4 = BitVec.ofNat 64 ft :=
      E3.slot_load (o := 144) hft
    have hc := errTagC_eval htag hftl
    refine walk_then hpl w1100 hwf2 ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨_, hn3, _⟩, _⟩ ↦ ?_,
        fun st3 ⟨_, ⟨_, _, hn3, _⟩, _⟩ ↦ ?_, fun st3 ⟨_, ⟨_, _, hn3, _⟩, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm7510 hrsp7510
      have hrax : (reg st3.data .rax).toNat % 2 ^ 32 = ft := by
        rw [show reg st3.data .rax = _ from hm3.regs .rax _ hrax7510]
        show ((c.env st2.data (hintEx hp i) [5] 0).load 0 152 4).toNat % 2 ^ 32 = ft
        rw [htag, E1.toNat_ofNat_lt (by omega)]
        omega
      refine (BitsBase.fault_exit_at (tv := .un .trunc .W32 (.reg .rax)) (ft := ft) hpl hE hbaby
        wHeapErr heapErr_leaf hon3 hpc3 (fun r ↦ ?_) hftl hft5 (hprog hon3) (.inl rfl) wFaultRet
        (by have h := faultRet_leaf; unfold FaultRet at h; exact h)).mono fun st hf ↦
          .inr (.inl ⟨e, hbb, EndAt.of_fault H.on hon2 hstep2 kl2 ⟨rfl, rfl⟩ hf
            hd3.symm hr3.symm⟩)
      show UnOp.apply .trunc .W32 (st3.data.regs.get64 .rax) = _
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have : ft < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt (a := _ % 2 ^ 32) (by omega), Nat.mod_eq_of_lt this]
      exact hrax
    all_goals
      have h' : ((SBool.cmp .eq .W32 (.load 0 152 4) (.lit 18446744073709551615)).not).eval
        (c.env st2.data (hintEx hp i) [5] 0) = false := hn3
      rw [hc] at h'
      simp at h'
      exact absurd h' hftn
  · -- `Ok k`: `run_at(k, 0, nbits)`.
    refine after (x' := y)
      (fun _ m' ↦ WordAt m'.dmem (c.slot 144) 4 (2 ^ 32 - 1) ∧
        WordAt m'.dmem (c.slot 144 + 4#64) 4 kk)
      (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr ↦ ?_)
      (fun m' hq ↦ by rw [hhb] at hq; exact hq)
    obtain ⟨kl2, w96, hm2, hwf2, hnb2, hrbx2⟩ := common st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
    obtain ⟨hniche, hk⟩ := hret
    rw [hslot148] at hk
    have hkl : kk < 2 ^ 32 := by have := lt_of_wordAt hk; simpa using this
    set env2 := c.env st2.data (hintEx hp i) [5] 0 with henv2
    have hb25 : env2.regions[5]? = some (hintAt hp i, 40) := rfl
    have htag : env2.load 0 152 4 = BitVec.ofNat 64 (2 ^ 32 - 1) := E3.slot_load (o := 144) hniche
    have hc := errTagC_eval htag (by decide)
    have hkk : env2.load 0 156 4 = BitVec.ofNat 64 kk := E3.slot_load (o := 148) hk
    have hg := gtC_eval (add_eval (e1 := .load 0 156 4) (e2 := .reg .rbx) hkk hrbx2) (by omega)
    have hz := zeroNC_eval hnb2 hnLt
    -- The base to slot `1352`: the loop at `s2`.
    have kept : ∀ S ∈ [w1100.S2, w1100.S3], ∀ st3 : MachineState, Match env2 S st3.data →
        kk + nbits ≤ maxCells →
        Kept c s L m y (hintAt hp i) st3.data ∧ reg st3.data .r14 = hintAt hp i := by
      intro S hS st3 hm3 hle
      obtain ⟨hww, -, hrsp, hbp, hr14⟩ := hS23 S hS
      obtain ⟨hon3, kl3, hst3⟩ := hon2.leaf hwf2 hm3 hrsp hww (hl := true) (by decide)
      refine ⟨⟨_, rfl, ⟨hon3, Step.trans H.on hon2 hstep2 hst3, kl2.trans kl3, rfl,
        ⟨rfl, rfl, rfl, rfl⟩, ?_⟩, (hm3.regs .rbp _ hbp).trans ptr2_eval⟩,
        (hm3.regs .r14 _ hr14).trans ((eval_ptr hb25 0).trans (BitVec.add_zero _))⟩
      exact hon2.slot_kept hwf2 hm3 hww (by simp) (by decide) (by decide) (by simp [baseLim]) w96
    have hok : ∀ (hle : kk + nbits ≤ maxCells),
        bitsBase s.mem s.r.fp (.heap ptr) nbits = .ok (kk, y) := fun hle ↦ by
      rw [bitsBase_heap_lt _ _ hlt, hhb]
      simp only [hle, ↓reduceIte]
    refine walk_then hpl w1100 hwf2 ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨_, ⟨hn3, _⟩, _⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hg3, _, _⟩, hpc3⟩ ↦ ?_,
        fun st3 ⟨hm3, ⟨hz3, hg3, _, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hz3, hg3, _, _⟩, hpc3⟩ ↦ ?_,
        trivial⟩
    · have h' : ((SBool.cmp .eq .W32 (.load 0 152 4) (.lit 18446744073709551615)).not).eval
        env2 = true := hn3
      rw [hc] at h'
      simp at h'
    · obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm7094 hrsp7094
      have h' : (gtC (.bin .add .W64 (.load 0 156 4) (.reg .rbx))).eval env2 = true := hg3
      rw [hg] at h'
      have hgt : maxCells < kk + nbits := of_decide_eq_true h'
      have hbb : bitsBase s.mem s.r.fp (.heap ptr) nbits = .error .outOfMemory := by
        rw [bitsBase_heap_lt _ _ hlt, hhb]
        simp only [show ¬ kk + nbits ≤ maxCells by omega, ↓reduceIte]
      exact (BitsBase.fault_exit_at (tv := .lit 6) (ft := 6) hpl hE hbaby wOom
        (by have h := oom_leaf; unfold FaultCall at h; exact h) hon3 hpc3 (fun _ ↦ rfl)
        (by decide) (by decide) (hprog hon3) (.inl rfl) wFaultRet
        (by have h := faultRet_leaf; unfold FaultRet at h; exact h)).mono fun st hf ↦
          .inr (.inl ⟨_, hbb, EndAt.of_fault H.on hon2 hstep2 kl2 ⟨rfl, rfl⟩ hf
            hd3.symm hr3.symm⟩)
    · -- `nbits ≠ 0`: the word's loop.
      have h' : (gtC (.bin .add .W64 (.load 0 156 4) (.reg .rbx))).eval env2 = false := hg3
      rw [hg] at h'
      have hle : kk + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h')
      have hz' : zeroNC.not.eval env2 = true := hz3
      rw [show zeroNC.not.eval env2 = !zeroNC.eval env2 from rfl, hz] at hz'
      have h0 : nbits ≠ 0 := by simpa using hz'
      obtain ⟨hK, -⟩ := kept _ (by simp) st3 hm3 hle
      exact .done _ (.inl ⟨_, _, hok hle, .inl ⟨h0, hpc3, hK, (hm3.regs .rax _ hax2).trans hkk,
        (hm3.regs .rbx _ hbx2).trans hnb2⟩⟩)
    · -- `nbits = 0`: `cl`'s block.
      have h' : (gtC (.bin .add .W64 (.load 0 156 4) (.reg .rbx))).eval env2 = false := hg3
      rw [hg] at h'
      have hle : kk + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h')
      have hz' : zeroNC.not.eval env2 = false := hz3
      rw [show zeroNC.not.eval env2 = !zeroNC.eval env2 from rfl, hz] at hz'
      have h0 : nbits = 0 := by simpa using hz'
      obtain ⟨hK, hr14⟩ := kept _ (by simp) st3 hm3 hle
      refine .done _ (.inl ⟨_, _, hok hle, .inr ⟨hpc3, hK, ?_, ?_, hr14⟩⟩)
      · rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ hdx3, h0]; simp [bitsWord]; rfl
      · rw [show reg st3.data .rax = _ from hm3.regs .rax _ hax3, h0]; simp [bitsWord]; rfl

/-- **`bits_base`**: from `HintPre` at the handler's entry (1086), `BitsOut`. -/
theorem bits_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewSpec c.rt c.S)
    (hH : MemHeapBaseSpec c.rt c.S) (hbaby : BabyBlocksPos) {bits : Exec.BitsDest}
    {dst nbits floor : Nat} (H : HintPre c s L i n hp sp (.log2Ceil bits dst nbits floor) sid m) :
    Eventually (step1 Host.exe) (BitsOut c k s L m bits nbits (hintAt hp i))
      ⟨m, Host.addrOf (k + 1086)⟩ := by
  have hF : log2CeilFields m.dmem (hintAt hp i) bits dst nbits floor := H.hint.1
  have hnw := H.on.frame_noWrap
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hnLt : nbits < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have htLt : bitsTag bits < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.1; simpa using this
  have hoLt : bitsOff bits < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2; simpa using this
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set env := c.env m (hintEx hp i) [5] (Host.addrOf (k + 1100)).toBitVec with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hint : ∀ {o v : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) 4 v →
      env.load 5 o 4 = BitVec.ofNat 64 v := fun hw ↦ load_of_wordAt (Env.base_eq hb5) hw
  have hNb := hint (o := 8) hF.2.1
  have hTag := hint (o := 16) hF.2.2.2.1
  have hOff := hint (o := 20) (by have := hF.2.2.2.2; rw [BitVec.add_assoc] at this; exact this)
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp := E3.slot_load (o := 48) H.iter.2.2.2.2.1
  have hfo : fpOffS.eval env = BitVec.ofNat 64 (s.r.fp + bitsOff bits) := add_eval hFp hOff
  have hEnd : frameEndS.eval env = BitVec.ofNat 64 (s.r.fp + bitsOff bits + nbits) :=
    add_eval hfo hNb
  have hg := gtC_eval hEnd (by omega)
  have hz := zeroNC_eval hNb hnLt
  have stackOf : ∀ {b : Bool}, stackL.eval env = b →
      (b = true → ∃ off, bits = .stack off) ∧ (b = false → ∃ ptr, bits = .heap ptr) := by
    intro b hb
    rw [stackL_eval hTag htLt] at hb
    subst hb
    cases bits with
    | stack off => exact ⟨fun _ ↦ ⟨off, rfl⟩, fun h ↦ by simp [bitsTag] at h⟩
    | heap ptr => exact ⟨fun h ↦ by simp [bitsTag] at h, fun _ ↦ ⟨ptr, rfl⟩⟩
  have hst0 : Step c s s [] m m := Step.of_fixed H.on (fun p hp ↦ hp) (W := fun _ ↦ False)
    (fun p _ ↦ rfl) (fun _ hp ↦ hp.elim)
  have kl0 : KeepsLocals c true m m := fun _ _ ↦ rfl
  -- A fault past `MAX_CELLS` from a quiet leaf of the entry.
  have oomAt : ∀ {f : Fault} (st1 : MachineState), Match env wEnt.S0 st1.data ∨ Match env wEnt.S3 st1.data →
      st1.pc = Host.addrOf (k + 7094) → bitsBase s.mem s.r.fp bits nbits = .error f →
      Eventually (step1 Host.exe) (BitsOut c k s L m bits nbits (hintAt hp i)) st1 := by
    intro f st1 hm1 hpc1 hbb
    obtain ⟨hm0, hr0, hm3, hr3, -⟩ := ent_leaf
    have hq : st1.data.dmem = m.dmem ∧ rspOf st1.data = rspOf m ∧ st1.data.df = m.df ∧
        On c s L st1.data := by
      rcases hm1 with hm1 | hm1
      · exact H.on.leaf_quiet hwf hm1 hm0 hr0
      · exact H.on.leaf_quiet hwf hm1 hm3 hr3
    obtain ⟨hd1, hr1, -, hon1⟩ := hq
    exact (BitsBase.fault_exit_at (tv := .lit 6) (ft := 6) hpl hE hbaby wOom
      (by have h := oom_leaf; unfold FaultCall at h; exact h) hon1 hpc1 (fun _ ↦ rfl)
      (by decide) (by decide) (hprog hon1) (.inl rfl) wFaultRet
      (by have h := faultRet_leaf; unfold FaultRet at h; exact h)).mono fun st hf ↦
        .inr (.inl ⟨_, hbb, EndAt.of_fault H.on H.on hst0 kl0 ⟨rfl, rfl⟩ hf hd1.symm hr1.symm⟩)
  obtain ⟨-, -, -, -, hS12, hff12, hax1, hdx1, hax2, hbx2, hww4, hff4, hrsp4, hrdi4, hrsi4, hrdx4,
    hrbx4, hr144⟩ := ent_leaf
  -- A frame run within `MAX_CELLS`: the base to slot `1352`, the loop at `s`.
  have frameLeaf : ∀ S ∈ [wEnt.S1, wEnt.S2], ∀ st1 : MachineState, Match env S st1.data →
      Kept c s L m s.mem (hintAt hp i) st1.data ∧ reg st1.data .r14 = hintAt hp i := by
    intro S hS st1 hm1
    obtain ⟨hww, -, hrsp, hbp, hr14⟩ := hS12 S hS
    obtain ⟨hon1, kl1, hst1⟩ := H.on.leaf hwf hm1 hrsp hww hff12
    refine ⟨⟨s, rfl, ⟨hon1, hst1, kl1, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩, (hm1.regs .rbp _ hbp).trans
      ptr2_eval⟩, (hm1.regs .r14 _ hr14).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _))⟩
    exact H.on.slot_kept hwf hm1 hww (by simp) (by decide) (by decide) (by simp [baseLim]) H.w96
  refine walk_then hpl wEnt hwf ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, ⟨hcg, hcs, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcz, hcg, hcs, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcz, hcg, hcs, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcc, hcs, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcc, hcs, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- A frame run past `MAX_CELLS`.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    have h' : (gtC frameEndS).eval env = true := hcg
    rw [hg] at h'
    have hgt : maxCells < s.r.fp + off + nbits := of_decide_eq_true h'
    refine oomAt (f := .outOfMemory) st1 (.inl hm1) hpc1 ?_
    rw [bitsBase_stack]
    simp only [show ¬ s.r.fp + off + nbits ≤ maxCells by omega, ↓reduceIte]
  · -- A frame run within, `nbits = 0`: `cl`'s block.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    have h' : (gtC frameEndS).eval env = false := hcg
    rw [hg] at h'
    have hle : s.r.fp + off + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h')
    have hz' : zeroNC.eval env = true := hcz
    rw [hz] at hz'
    have h0 : nbits = 0 := of_decide_eq_true hz'
    obtain ⟨hK, hr14⟩ := frameLeaf _ (by simp) st1 hm1
    refine .done _ (.inl ⟨_, _, by rw [bitsBase_stack]; simp only [hle, ↓reduceIte]; rfl,
      .inr ⟨hpc1, hK, ?_, ?_, hr14⟩⟩)
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx1, h0]; simp [bitsWord]; rfl
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ hax1, h0]; simp [bitsWord]; rfl
  · -- A frame run within: the word's loop.
    obtain ⟨off, rfl⟩ := (stackOf hcs).1 rfl
    have h' : (gtC frameEndS).eval env = false := hcg
    rw [hg] at h'
    have hle : s.r.fp + off + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h')
    have hz' : zeroNC.eval env = false := hcz
    rw [hz] at hz'
    have h0 : nbits ≠ 0 := of_decide_eq_false hz'
    obtain ⟨hK, -⟩ := frameLeaf _ (by simp) st1 hm1
    refine .done _ (.inl ⟨_, _, by rw [bitsBase_stack]; simp only [hle, ↓reduceIte]; rfl,
      .inl ⟨h0, hpc1, hK, ?_, (hm1.regs .rbx _ hbx2).trans hNb⟩⟩)
    rw [show reg st1.data .rax = _ from hm1.regs .rax _ hax2]
    exact trunc_eval hfo (by unfold maxCells at hle; omega)
  · -- A heap run's cell past `MAX_CELLS`.
    obtain ⟨ptr, rfl⟩ := (stackOf hcs).2 rfl
    have hge : maxCells ≤ s.r.fp + ptr := by
      have h' : (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env = true := hcc
      rw [show (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env =
        !(SBool.cmp .ult .W64 fpOffS (.lit 268435456)).eval env from rfl,
        ult_lit_eval hfo (by omega) (by decide)] at h'
      have := of_decide_eq_false ((Bool.not_eq_true' _).mp h')
      unfold maxCells; simp [bitsOff] at this; omega
    exact oomAt st1 (.inr hm1) hpc1 (bitsBase_heap_ge _ _ hge)
  · -- The call of `heap_base::<Mem>`.
    obtain ⟨ptr, rfl⟩ := (stackOf hcs).2 rfl
    have hlt : s.r.fp + ptr < maxCells := by
      have h' : (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env = false := hcc
      rw [show (SBool.cmp .ult .W64 fpOffS (.lit 268435456)).not.eval env =
        !(SBool.cmp .ult .W64 fpOffS (.lit 268435456)).eval env from rfl,
        ult_lit_eval hfo (by omega) (by decide)] at h'
      have := of_decide_eq_true ((Bool.not_eq_false' _).mp h')
      unfold maxCells; simp [bitsOff] at this; omega
    exact heap_call hpl hE hH hbaby H hlt hm1 hpc1

#guard_axioms heap_call
#guard_axioms bits_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil

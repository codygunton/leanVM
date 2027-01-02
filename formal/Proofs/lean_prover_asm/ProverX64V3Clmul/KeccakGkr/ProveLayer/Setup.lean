module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Stop
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `prove_layer`'s set-up of `skip_sums`' dispatch (x86-64)

From directive `2425`: the closure's words (`written`, `n_blocks`, the weights, the task closure
and the job's `run`) in the frame, the tasks' count, `TOPOLOGY`'s `T` threads, and the allocation
of `T` slots of `128` bytes (`posix_memalign`), to `2498`, where the slots are emptied
(`SlotInit`). The one stop is that this allocation is refused (`layerStage`). The code also tests that the slots' size
is in range, and that test passes: fewer than `2 ^ 56` threads, `SetupPre.few`.

`setup_run`: from the caller's state `SetupPre` at `2425` to `SetupOut` at `2498`, or that stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip (posix_memalign_call)
open ProverX64V3Clmul.Trace (writesIn eval_load)

set_option Elab.async false

@[expose] public section

/-- The cold blocks' heads. -/
abbrev coldCuts : List Nat := (jumpTargets.map Prod.snd).filter (9900 ≤ ·)

/-- RSP, the frame's offset `16`. -/
abbrev fr16 : Reg64 × Sym := (.rsp, .ptr 0 16)

/-- The closure's words: the frame, the witness's header, `TOPOLOGY`. -/
def suA : SState :=
  initRo [1, 2] [74480, 88, 20] [fr16] [(topologyLabel, 2)] [] [(.load 0 1128 8, 1, 0)]

/-- The threads' count: the frame, `TOPOLOGY`. -/
def suB : SState := initRo [1] [74480, 20] [fr16] [(topologyLabel, 1)]

/-- The allocation's call. -/
def suC : SState := gS "posix_memalign" [74480] [] [fr16] [] []

/-- The frame. -/
def suD : SState := init [74480] [fr16]

end

public section

sym_walk ksuA := run code jumpTargets (2454 :: coldCuts) 2425 suA
sym_walk ksuB := run code jumpTargets (2474 :: coldCuts) 2454 suB
sym_walk ksuC := run code jumpTargets (2498 :: coldCuts) 2474 suC
sym_walk ksuD := run code jumpTargets (2498 :: coldCuts) 2482 suD

/-- `TOPOLOGY` is not initialized. -/
abbrev topoC (r : Nat) : SBool :=
  .not (.cmp .eq .W32 (.bin .and .W32 (.load r 16 4) (.load r 16 4)) (.lit 0))

/-- The witness's `n_blocks`, as the code computes it. -/
abbrev nbS : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 1 64 1))) (.lit 9)

/-- The threads, and the slots' bytes. -/
abbrev thrS : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 8 8)
abbrev bytS : Sym := .bin .shl .W64 thrS (.lit 7)

/-- `a > b` as the code's `seta` has it, in the low byte of `x`. -/
abbrev gtS (x a b : Sym) : Sym :=
  .bin .merge .W8 x (.ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) (.lit 1) (.lit 0))

/-- The slots' size is in range. -/
abbrev fitC : SBool := .cmp .eq .W8 (.bin .or .W8 (gtS (.reg .rcx) bytS (.load 0 656 8))
  (gtS (.lit 144115188075855871) thrS (.lit 144115188075855871))) (.lit 0)

/-- `posix_memalign` failed. -/
abbrev paC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))

/-- The slots' pointer is null, after `posix_memalign` gave no error. -/
abbrev nullC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 11472 8) (.load 0 11472 8)) (.lit 0)

abbrev hErr : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

@[expose] def okSA (lf : Leaf) : Bool :=
  (decide (lf.stop = .at 9982) && decide ((topoC 2, true) ∈ lf.conds)) ||
    (decide (lf.stop = .at 2454) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 16)) &&
      decide (lf.S.reg .rbx = some (.bin .mul .W64 (.load 1 80 8) (.load 0 1120 8))) &&
      wroteAt 0 1024 8 nbS lf.S.mem && wroteAt 0 1800 8 (.load 1 80 8) lf.S.mem &&
      wroteAt 0 49872 8 (.ptr 0 1800) lf.S.mem && wroteAt 0 49880 8 (.ptr 0 1024) lf.S.mem &&
      wroteAt 0 49888 8 (.ptr 0 1104) lf.S.mem && wroteAt 0 49896 8 (.ptr 0 2448) lf.S.mem &&
      wroteAt 0 1264 8 (.load 0 360 8) lf.S.mem && wroteAt 0 1272 8 (.reg .r13) lf.S.mem &&
      wroteAt 0 3024 8 (.ptr 0 1264) lf.S.mem && wroteAt 0 3040 8 (.reg .r14) lf.S.mem &&
      keepsBy 0 74480 [(1024, 1032), (1264, 1280), (1800, 1808), (3024, 3048), (49872, 49904)] lf.S.mem && keepR [.rbp] lf.S)

@[expose] def okSB (lf : Leaf) : Bool :=
  decide (lf.stop = .call hErr 2473) && decide ((fitC, false) ∈ lf.conds) ||
    (decide (lf.stop = .at 2474) && decide ((fitC, true) ∈ lf.conds) && writesIn [0] lf.S &&
      decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR [.rbp, .rbx] lf.S && decide (lf.S.reg .r12 = some thrS) &&
      decide (lf.S.reg .r14 = some (.load 1 0 8)) && decide (lf.S.reg .r15 = some (.load 1 8 8)) &&
      decide (lf.S.reg .rdx = some bytS) && wroteAt 0 176 8 bytS lf.S.mem &&
      keepsBy 0 74480 [(176, 184)] lf.S.mem)

@[expose] def okSC (lf : Leaf) : Bool :=
  decide ((zC .rdx, true) ∈ lf.conds) && decide (lf.stop = .at 2498) ||
    (decide (lf.stop = .call "posix_memalign" 2482) && writesIn [0] lf.S &&
      decide (lf.S.reg .rsp = some (.ptr 0 8)) && keepR [.rbp, .rbx, .r12, .r14, .r15, .rdx] lf.S &&
      decide (lf.S.reg .rdi = some (.ptr 0 11472)) && decide (lf.S.reg .rsi = some (.lit 128)) &&
      keepsBy 0 74480 [(8, 16), (11472, 11480)] lf.S.mem && decide (lf.S.reg .r13 = some (.lit 128)))

@[expose] def okSD (lf : Leaf) : Bool :=
  decide (lf.stop = .call hErr 2473) && decide (lf.S.reg .rdi = some (.reg .r13)) &&
      (decide ((paC, true) ∈ lf.conds) || decide ((paC, false) ∈ lf.conds) && decide ((nullC, true) ∈ lf.conds)) ||
    (decide (lf.stop = .at 2498) && decide ((paC, false) ∈ lf.conds) && writesIn [0] lf.S &&
      decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR [.rbp, .rbx, .r12, .r14, .r15] lf.S &&
      wroteAt 0 112 8 (.reg .r12) lf.S.mem && wroteAt 0 208 8 (.load 0 11472 8) lf.S.mem &&
      keepsBy 0 74480 [(112, 120), (208, 216)] lf.S.mem)

theorem okSA_run : ∃ lv, run code jumpTargets (2454 :: coldCuts) 2425 suA = some lv ∧ lv.all okSA = true :=
  ⟨_, ksuA, by heavy_decide⟩
theorem okSB_run : ∃ lv, run code jumpTargets (2474 :: coldCuts) 2454 suB = some lv ∧ lv.all okSB = true :=
  ⟨_, ksuB, by heavy_decide⟩
theorem okSC_run : ∃ lv, run code jumpTargets (2498 :: coldCuts) 2474 suC = some lv ∧ lv.all okSC = true :=
  ⟨_, ksuC, by heavy_decide⟩
theorem okSD_run : ∃ lv, run code jumpTargets (2498 :: coldCuts) 2482 suD = some lv ∧ lv.all okSD = true :=
  ⟨_, ksuD, by heavy_decide⟩

/-! ## The tests -/

/-- Two `seta`s or'ed, tested against zero. -/
theorem seta_or (x y : BitVec 64) (p q : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if p then 1#64 else 0#64))
      (BinOp.apply .merge .W8 y (if q then 1#64 else 0#64))) 0#64 = (!p && !q) := by
  rw [show BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if p then 1#64 else 0#64))
      (BinOp.apply .merge .W8 y (if q then 1#64 else 0#64)) =
    ext .W8 (low .W8 (BinOp.apply .merge .W8 x (if p then 1#64 else 0#64)) |||
      low .W8 (BinOp.apply .merge .W8 y (if q then 1#64 else 0#64))) from rfl, Skip.low8_merge, Skip.low8_merge]
  cases p <;> cases q <;> decide

/-- A 32-bit register's test against zero. -/
theorem test32 (x : BitVec 64) (h : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0#64 = true) :
    x.setWidth 32 = 0 := by
  have h1 : (((x.setWidth 32 &&& x.setWidth 32).setWidth 64).setWidth 32 == (0#64).setWidth 32) = true := h
  rw [beq_iff_eq, BitVec.and_self] at h1
  have h2 := congrArg BitVec.toNat h1
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.setWidth 32 0#64).toNat = 0 from rfl] at h2
  rw [show (0 : BitVec 32).toNat = 0 from rfl]
  simp only [BitVec.toNat_setWidth] at h2 ⊢
  omega

theorem test32' (x : BitVec 64) (h : x.setWidth 32 = 0) : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0#64 = true := by
  show (((x.setWidth 32 &&& x.setWidth 32).setWidth 64).setWidth 32 == (0#64).setWidth 32) = true
  rw [h]; rfl

/-! ## The run -/

/-- The frame's ranges the set-up writes. -/
abbrev suDirty : List (Nat × Nat) := [(0, 16), (1024, 1032), (1264, 1280), (1800, 1808), (3024, 3048),
  (49872, 49904), (176, 184), (11472, 11480), (112, 120), (208, 216)]

/-- **The caller's words at `2425`**: the witness at `q`, `written` `wr` and `2 ^ lg` blocks' log `lg` in
it; `nr` rounds; the weights `W`, `nw` of them; `T` threads. -/
structure SetupPre [Host] (c : DispCtx) (X : BitVec 64 → Prop) (q W : BitVec 64)
    (lg wr nr nw T : Nat) (m : MachineData) : Prop where
  qW : WordAt m.dmem (c.base + BitVec.ofNat 64 1128) 8 q.toNat
  qX : (∀ p, InRange q 88 p → X p) ∧ NoWrap q 88
  lgW : WordAt m.dmem (q + BitVec.ofNat 64 64) 1 lg ∧ lg < 64
  wrW : WordAt m.dmem (q + BitVec.ofNat 64 80) 8 wr
  nrW : WordAt m.dmem (c.base + BitVec.ofNat 64 1120) 8 nr
  wW : WordAt m.dmem (c.base + BitVec.ofNat 64 360) 8 W.toNat
  r13 : reg m .r13 = BitVec.ofNat 64 nw
  r14 : reg m .r14 = c.base + BitVec.ofNat 64 49872
  topo : TopologyAt T m.dmem ∧ T < 2 ^ 64
  topoX : (∀ p, InRange (addrOf topologyLabel) 20 p → X p) ∧ NoWrap (addrOf topologyLabel) 20
  /-- A fact about the machine: the slots' size, `128 * T` bytes, is in range. -/
  few : T < 2 ^ 56
  /-- The largest size that the code allows, which `prove_layer` wrote in its first dispatch. -/
  capW : WordAt m.dmem (c.base + BitVec.ofNat 64 656) 8 (2 ^ 63 - 128)

/-- **At `2498`**: `T` slots allocated at `p`; the tasks' count in RBX; the closure's words. -/
structure SetupOut [Host] (c : DispCtx) (X : BitVec 64 → Prop) (W : BitVec 64)
    (lg wr nr nw T : Nat) (m0 : MachineData) (σ : RtState) (p : BitVec 64) (σ' : RtState) (m : MachineData) :
    Prop where
  st : LSt c 16 X suDirty m0 σ' m
  slots : SlotStart c.base p T m
  live : σ'.live = (p, 128 * T) :: σ.live
  off : ∀ q, InRange p (128 * T) q → ¬ X q ∧ ¬ skipK.Stk c q ∧ ((m0.dmem.get? q).isSome → σ.own q)
  threads : SameThreads σ σ'
  rbx : reg m .rbx = BitVec.ofNat 64 (wr * nr)
  nb : WordAt m.dmem (c.base + BitVec.ofNat 64 1024) 8 (2 ^ lg / 512)
  wr : WordAt m.dmem (c.base + BitVec.ofNat 64 1800) 8 (wr % 2 ^ 64)
  init : WordAt m.dmem (c.base + BitVec.ofNat 64 1264) 8 W.toNat ∧
    WordAt m.dmem (c.base + BitVec.ofNat 64 1272) 8 (nw % 2 ^ 64)
  run : WordAt m.dmem (c.base + BitVec.ofNat 64 3024) 8 (c.base + BitVec.ofNat 64 1264).toNat ∧
    WordAt m.dmem (c.base + BitVec.ofNat 64 3040) 8 (c.base + BitVec.ofNat 64 49872).toNat
  fold : ∀ e ∈ [(49872, 1800), (49880, 1024), (49888, 1104), (49896, 2448)],
    WordAt m.dmem (c.base + BitVec.ofNat 64 e.1) 8 (c.base + BitVec.ofNat 64 e.2).toNat
  bytes : WordAt m.dmem (c.base + BitVec.ofNat 64 176) 8 (128 * T)
  cap : WordAt m.dmem (c.base + BitVec.ofNat 64 112) 8 T

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {q W : BitVec 64} {lg wr nr nw T : Nat}
  {σ : RtState}

/-- **The slots' allocation and its test** (`2474` to `2498`): from the state at `2474`, the bytes in RDX. -/
theorem alloc_run (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hpm : PosixMemalignSpec c.rt Si)
    {st : MachineState} (h : LSt c 16 X [(0, 16)] st.data σ st.data) (hT1 : 1 ≤ T) (hT : T < 2 ^ 57)
    (hpc : st.pc = Host.addrOf (k + 2474)) (hdx : reg st.data .rdx = BitVec.ofNat 64 (128 * T))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 T)
    (hsum : reg st.data .r15 + reg st.data .r14 = BitVec.ofNat 64 T) :
    Eventually (step1 Host.exe) (fun st' ↦ StageStop (layerStage k) st st' ∨ (st'.pc = Host.addrOf (k + 2498) ∧
      ∃ p σ', LSt c 16 X [(0, 16), (11472, 11480), (112, 120), (208, 216)] st.data σ' st'.data ∧
        SlotStart c.base p T st'.data ∧ σ'.live = (p, 128 * T) :: σ.live ∧ SameThreads σ σ' ∧
        (∀ q, InRange p (128 * T) q → ¬ X q ∧ ¬ skipK.Stk c q ∧ ((st.data.dmem.get? q).isSome → σ.own q)) ∧
        reg st'.data .rbx = reg st.data .rbx ∧
        WordAt st'.data.dmem (c.base + BitVec.ofNat 64 112) 8 T)) st := by
  have hgot := h.regGot (f := "posix_memalign") (by decide)
  have hm0 : Match (LEnv st.data c [(gotAddr "posix_memalign", 8)] [1] (Host.addrOf (k + 2482)).toBitVec)
      suC st.data :=
    gS_match (rs := []) (ss := []) (ro := []) (known := [fr16]) (lb := []) (al := []) trivial rfl
      ⟨h.rsp, trivial⟩ trivial trivial hgot.2
  have hwf0 : (LEnv st.data c [(gotAddr "posix_memalign", 8)] [1] (Host.addrOf (k + 2482)).toBitVec).WFRo :=
    h.wfG (rs := []) (ro := []) (f := "posix_memalign") (by decide) (by simp) (by simp)
  obtain ⟨lv, hw, hall⟩ := okSC_run
  refine andReach (walk_cases hp hw hwf0 (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st1 h' ↦ .done _ fun q1 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okSC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.2]; trivial
    · rw [h.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okSC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨hz, -⟩ | ⟨⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hdi⟩, hsi⟩, hko⟩, h13⟩
  · have h0 := mem_of_allOf hcs hz
    have : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rdx) (reg st.data .rdx))
      (BitVec.ofNat 64 0) = true := h0
    rw [hdx, and64_self', ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide), decide_eq_true_eq] at this
    omega
  rw [hs1] at hpc1
  obtain ⟨hpc1, hret1⟩ := hpc1
  have kr1 := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  have L1 : LSt c 8 X [(0, 16), (11472, 11480)] st.data σ st1.data :=
    h.walk hm1 hwf0 rfl rfl rfl hwi (ws := [(0, 16), (11472, 11480)]) (by
        refine List.all_eq_true.mpr fun i hi ↦ ?_
        have := List.all_eq_true.mp hko i hi
        simp only [Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at this ⊢
        rcases this with h | h | h
        · exact .inl h
        · exact .inr (.inl (by omega))
        · exact .inr (.inr h)) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr)
  have hdi1 : reg st1.data .rdi = c.base + BitVec.ofNat 64 11472 := (hm1.regs .rdi _ hdi).trans
    (congrArg (c.base + ·) (show BitVec.ofInt 64 11472 = BitVec.ofNat 64 11472 by decide))
  have hsi1 : reg st1.data .rsi = 128#64 := hm1.regs .rsi _ hsi
  have hdx1 : (reg st1.data .rdx).toNat = 128 * T := by
    rw [kr1 .rdx (by simp), hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfN := h.fr.frame_nw
  refine andReach (posix_memalign_call hpm hpc1 (L1.rtPre hSi) (.of (by
      rw [L1.rsp, h.fr.base_add (o := 8) (show 8 < 74480 by decide)]
      have := h.fr.al; omega) L1.df) ⟨7, by decide, by rw [hsi1]; rfl⟩ ?_ ?_ ?_ ?_
    (by omega) fun st2 σ' hpc2 hrsp2 hsv hdf2 hF hres ↦ .done _ fun q2 ↦ ?_)
  · rw [hdi1]; intro i hi; rw [add_add_ofNat]; exact (L1.frameAt (by omega)).1
  · rw [hdi1]
    show (c.base + BitVec.ofNat 64 11472).toNat + 8 ≤ 2 ^ 64
    rw [L1.fr.base_add (o := 11472) (show 11472 < 74480 by decide)]
    have hfN : c.base.toNat + 74480 ≤ 2 ^ 64 := hfN
    omega
  · rw [hdi1]; intro i hi; rw [add_add_ofNat]
    exact ⟨(L1.frameAt (by omega)).2, L1.offScratch hSi (by omega) (by omega)⟩
  · rw [hdi1]; exact L1.gotFrame (by decide)
  have L2 : LSt c 16 X [(0, 16), (11472, 11480)] st.data σ' st2.data :=
    L1.call hSi (D := fun _ ↦ False) hF hrsp2 hdf2 (hsv.1 .rbp rfl) (fun q hq ↦ by
      rcases hq with hq | hq
      · exact .inl hq
      · rw [hdi1] at hq
        obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
        exact .inr (.inl ⟨(11472, 11480), by simp, 11472 + i, by omega, by omega, by omega, add_add_ofNat ..⟩))
      (fun _ h ↦ h.elim) fun _ h ↦ h.elim
  have kr2 : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st2.data r = reg st.data r := fun r hr ↦
    (hsv.1 r ((by decide : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], calleeSaved r = true) r hr)).trans
      (kr1 r (List.mem_cons_of_mem _ (List.mem_append_left [Reg64.rdx] hr)))
  have hm2 : Match (LEnv st2.data c [] [] (Host.addrOf (k + 2473)).toBitVec) suD st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨L2.rsp, trivial⟩ trivial trivial trivial
  obtain ⟨lv, hw, hall⟩ := okSD_run
  have hwf2 := L2.wf (rs := []) (ro := []) (ret := (Host.addrOf (k + 2473)).toBitVec) (by simp) (by simp)
  refine andReach (walk_cases hp hw hwf2 (fun lf hlf ↦ ?_) (hpc2.trans hret1) hm2 fun lf hlf st3 h' ↦ .done _ fun q3 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okSD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.1.1]; rfl
    · rw [h.1.1.1.1.1.1.1]; trivial
  obtain ⟨hm3, hcs, hpc3⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okSD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rw [hdi1] at hres
  rcases hl with ⟨⟨hs1, hdi3⟩, hwhy⟩ | ⟨⟨⟨⟨⟨⟨⟨hs1, hc⟩, hwi3⟩, hsp3⟩, hkr3⟩, w1⟩, w2⟩, hko3⟩
  · rw [hs1] at hpc3
    have hdi' : reg st3.data .rdi = 128#64 :=
      (hm3.regs .rdi _ hdi3).trans ((hsv.1 .r13 (by decide)).trans (hm1.regs .r13 _ h13))
    have hne : (reg st2.data .rax).setWidth 32 ≠ 0 := fun h0 ↦ by
      rcases hwhy with hc | ⟨-, hc⟩
      · have h1 : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) 0#64) = true := mem_of_allOf hcs hc
        rw [test32' _ h0] at h1
        exact absurd h1 (by decide)
      · obtain ⟨p, hpw, -, -, hlive⟩ := (hres.resolve_right fun h ↦ h.1 h0).2
        have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (Env.load _ 0 11472 8) (Env.load _ 0 11472 8)) (BitVec.ofNat 64 0) = true :=
          mem_of_allOf hcs hc
        rw [eval_load (r := 0) hpw, BitVec.ofNat_toNat, BitVec.setWidth_eq, and64_self'] at h1
        have h2 : p = 0 := by simpa [CmpOp.apply, NativeRustcX64.Sym.low] using h1
        exact (L2.live (p := (p, (reg st1.data .rdx).toNat)) (by rw [hlive]; exact List.mem_cons_self)).2.2.1 h2
    exact .done _ (.inl (layer_lib (i := 2481) (l := "posix_memalign@GOTPCREL") (by decide) rfl q1 hpc1 hret1 q2 hpc2 hrsp2 hne q3
      (.inl ⟨hpc3.1, (by rw [hdi']; decide), (hres.resolve_left fun h ↦ hne h.1).2.2⟩)))
  rw [hs1] at hpc3
  have hz : (reg st2.data .rax).setWidth 32 = 0 := test32 _ (by
    have h0 := mem_of_allOf hcs hc
    have : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) 0#64) = false := h0
    simpa using this)
  rcases hres with ⟨-, p, hpw, hH, -, hlive⟩ | ⟨hne, -⟩
  swap
  · exact absurd hz hne
  rw [hdx1] at hH hlive
  have L3 : LSt c 16 X [(0, 16), (11472, 11480), (112, 120), (208, 216)] st.data σ' st3.data :=
    L2.walk hm3 hwf2 rfl rfl rfl hwi3 hko3 (by simp) (by simp) (r' := 16) hsp3 (keepR_rbp hkr3)
  have kr3 := keepR_get hkr3 hm3 (m := st2.data) fun _ ↦ rfl
  have hreg : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st3.data r = reg st.data r := fun r hr ↦
    (kr3 r (List.mem_cons_of_mem _ hr)).trans (kr2 r hr)
  have hword : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 74480 → wroteAt 0 o 8 v lf.S.mem = true →
      WordAt st3.data.dmem (c.base + BitVec.ofNat 64 o) 8
        (v.eval (LEnv st2.data c [] [] (Host.addrOf (k + 2473)).toBitVec)).toNat := fun ho hw ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm3.bytesAt_write rfl ho (wroteAt_get hw))
  have hoff : ∀ q, InRange p (128 * T) q →
      ¬ X q ∧ ¬ skipK.Stk c q ∧ ((st.data.dmem.get? q).isSome → σ.own q) := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hq
    have hk : ∀ a, (st.data.dmem.get? a).isSome → (st1.data.dmem.get? a).isSome := fun a ha ↦
      hm1.kept_ro hwf0 a ha
    rcases (hH.2.2 i hi).1 with h1 | h1 | h1
    · exact ⟨fun hX ↦ (L1.keep _ hX).2.2 h1, fun hs ↦ (L1.stk _ hs).2.1 h1, fun _ ↦ h1⟩
    · exact ⟨fun hX ↦ not_isNone_of_isSome (L1.keep _ hX).2.1 h1,
        fun hs ↦ not_isNone_of_isSome (L1.stk _ hs).1 h1, fun h2 ↦ (not_isNone_of_isSome (hk _ h2) h1).elim⟩
    · exact h1.elim
  have hNp : NoWrap p (128 * T) := hH.2.1
  refine .done _ (.inr ⟨hpc3, p, σ', L3, ⟨L3.rsp, (hreg .r12 (by simp)).trans h12, ?_, ?_, ⟨?_, hfN⟩, ?_, ?_, hT⟩,
    hlive, hF.2.2.2.2.2.2.1, hoff, hreg .rbx (by simp), ?_⟩)
  · rw [hreg .r15 (by simp), hreg .r14 (by simp)]; exact hsum
  · have := hword (by decide) w2
    rwa [show (Sym.load 0 11472 8).eval (LEnv st2.data c [] [] (Host.addrOf (k + 2473)).toBitVec) = p from by
      refine (eval_load (r := 0) hpw).trans ?_
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this
  · exact fun i hi ↦ (L3.frameAt hi).1
  · exact ⟨(L3.live (p := (p, 128 * T)) (by rw [hlive]; exact List.mem_cons_self)).1, hNp⟩
  · exact apart_of_off hNp hfN (by omega) (Nat.succ_pos _) fun q hq hin ↦ (hoff q hq).2.1 (h.fr.frame_stk hin)
  · have := hword (by decide) w1
    rwa [show (Sym.reg .r12).eval (LEnv st2.data c [] [] (Host.addrOf (k + 2473)).toBitVec) = BitVec.ofNat 64 T from
      (kr2 .r12 (by simp)).trans h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this

/-- **The set-up of the dispatch, to the slots' allocation**: from the caller's state at `2425`, a stop or
`SetupOut` at `2498`. -/
theorem setup_run (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hpm : PosixMemalignSpec c.rt Si)
    {st : MachineState} (h : LSt c 16 X [(0, 16)] st.data σ st.data)
    (H : SetupPre c X q W lg wr nr nw T st.data) (hpc : st.pc = Host.addrOf (k + 2425)) :
    Eventually (step1 Host.exe) (fun st' ↦ StageStop (layerStage k) st st' ∨ (st'.pc = Host.addrOf (k + 2498) ∧
      ∃ p σ', SetupOut c X W lg wr nr nw T st.data σ p σ' st'.data)) st := by
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := TopologyAt.counts H.topo.1
  have honce := TopologyAt.once H.topo.1
  -- the closure's words
  have hrs : ∀ e ∈ [(q, 88), (addrOf topologyLabel, 20)], Reg1 c st.data e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h.regX (by decide) H.qX.2 H.qX.1
    · exact h.regX (by decide) H.topoX.2 H.topoX.1
  have hwf0 := h.wf (ro := [1, 2]) (ret := 0) hrs (by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide)
  have hm0 : Match (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]) suA st.data :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨h.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨by
      refine (eval_load (r := 0) H.qW).trans ?_
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.add_zero _).symm, trivial⟩
  obtain ⟨lv, hw, hall⟩ := okSA_run
  refine andReach (walk_cases hp hw hwf0 (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st1 h' ↦ .done _ fun q1 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okSA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.1]; trivial
    · rw [h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1]; trivial
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okSA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨-, hc⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hbx⟩, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩, w8⟩, w9⟩, w10⟩, hko⟩, hkr⟩
  · have h0 := mem_of_allOf hcs hc
    have : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32
      ((LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]).load 2 16 4)
      ((LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]).load 2 16 4)) (BitVec.ofNat 64 0)) = true := h0
    rw [eval_load (r := 2) honce] at this
    exact absurd this (by decide)
  rw [hs1] at hpc1
  have L1 : LSt c 16 X [(0, 16), (1024, 1032), (1264, 1280), (1800, 1808), (3024, 3048), (49872, 49904)]
      st.data σ st1.data :=
    h.walk hm1 hwf0 rfl rfl rfl hwi hko (by simp) (fun ab hab ↦ List.mem_cons_of_mem _ hab) (r' := 16) hsp (keepR_rbp hkr)
  have hword : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 74480 → wroteAt 0 o 8 v lf.S.mem = true →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8
        (v.eval (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2])).toNat := fun ho hw ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write rfl ho (wroteAt_get hw))
  have hptr : ∀ {o v : Nat}, o + 8 ≤ 74480 → wroteAt 0 o 8 (.ptr 0 (v : Int)) lf.S.mem = true →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 (c.base + BitVec.ofNat 64 v).toNat := fun {o v} ho hw ↦ by
    have := hword ho hw
    rwa [show (Sym.ptr 0 (v : Int)).eval (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]) =
      c.base + BitVec.ofNat 64 v from congrArg (c.base + ·) (BitVec.ofInt_natCast ..)] at this
  have hbx1 : reg st1.data .rbx = BitVec.ofNat 64 (wr * nr) := (hm1.regs .rbx _ hbx).trans (by
    show BinOp.apply .mul .W64 ((LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]).load 1 80 8)
      ((LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]).load 0 1120 8) = _
    rw [eval_load (r := 1) H.wrW, eval_load (r := 0) H.nrW, ProverX64V3Clmul.Trace.mul_apply])
  -- the threads and the slots' size
  have hT64 := H.topo.2
  have hperf1 := L1.wordX (n := 8) (fun i hi ↦ H.topoX.1 _ (inRange_of_lt _ (show i < 20 by omega))) hperf
  have heff1 := L1.wordX (n := 8) (fun i hi ↦ H.topoX.1 _ (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact inRange_of_lt _ (show 8 + i < 20 by omega))) heff
  have hwf1 := L1.wf (rs := [(addrOf topologyLabel, 20)]) (ro := [1])
    (ret := (Host.addrOf (k + 2473)).toBitVec) (by
      intro e he; rw [List.mem_singleton] at he; subst he
      exact L1.regX (by decide) H.topoX.2 H.topoX.1) (by
      intro j hj; simp only [List.length_singleton] at hj; obtain rfl : j = 0 := by omega
      decide)
  have hm1' : Match (LEnv st1.data c [(addrOf topologyLabel, 20)] [1] (Host.addrOf (k + 2473)).toBitVec) suB
      st1.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨L1.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  obtain ⟨lv, hw, hall⟩ := okSB_run
  refine andReach (walk_cases hp hw hwf1 (fun lf hlf ↦ ?_) hpc1 hm1' fun lf hlf st2 h' ↦ .done _ fun q2 ↦ ?_)
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okSB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.1]; rfl
    · rw [h.1.1.1.1.1.1.1.1.1.1]; trivial
  obtain ⟨hm2, hcs, hpc2⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okSB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  set env1 := LEnv st1.data c [(addrOf topologyLabel, 20)] [1] (Host.addrOf (k + 2473)).toBitVec with henv1
  have e1 : env1.load 1 0 8 = BitVec.ofNat 64 perf := eval_load (r := 1) (by
    rw [show env1.base 1 + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]; exact hperf1)
  have e2 : env1.load 1 8 8 = BitVec.ofNat 64 eff := eval_load (r := 1) heff1
  have hthr : thrS.eval env1 = BitVec.ofNat 64 T := by
    show BinOp.apply .add .W64 (env1.load 1 0 8) (env1.load 1 8 8) = _
    rw [e1, e2, ProverX64V3Clmul.Trace.add_ofNat_apply, hTT]
  have hbyt : bytS.eval env1 = BitVec.ofNat 64 (128 * T) := by
    show BinOp.apply .shl .W64 (thrS.eval env1) (BitVec.ofNat 64 7) = _
    rw [hthr, ProverX64V3Clmul.Trace.shl_apply _ _ (by decide), show (2 : Nat) ^ 7 = 128 from rfl]
  have hT57 : T < 2 ^ 57 := Nat.lt_trans H.few (by decide)
  rcases hl with ⟨-, hc⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hc⟩, hwi2⟩, hsp2⟩, hkr⟩, h12⟩, h14⟩, h15⟩, hdx⟩, wb⟩, hko2⟩
  · -- the size is in range
    have h0 := mem_of_allOf hcs hc
    have h1 : CmpOp.apply .eq .W8 (BinOp.apply .or .W8
        (BinOp.apply .merge .W8 (env1.regs .rcx) (if (!(CmpOp.apply .ult .W64 (bytS.eval env1) (env1.load 0 656 8)) &&
          !(CmpOp.apply .eq .W64 (bytS.eval env1) (env1.load 0 656 8))) = true then 1#64 else 0#64))
        (BinOp.apply .merge .W8 (BitVec.ofNat 64 144115188075855871)
          (if (!(CmpOp.apply .ult .W64 (thrS.eval env1) (BitVec.ofNat 64 144115188075855871)) &&
          !(CmpOp.apply .eq .W64 (thrS.eval env1) (BitVec.ofNat 64 144115188075855871))) = true then 1#64 else 0#64)))
        0#64 = false := h0
    have hcap : env1.load 0 656 8 = BitVec.ofNat 64 (2 ^ 63 - 128) := eval_load (r := 0) (L1.word (o := 656) (by decide) (fun i hi ab hab ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) H.capW)
    have hfew := H.few
    rw [seta_or, hcap, hbyt, hthr, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide), ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide),
      ProverX64V3Clmul.Trace.ult_apply hT64 (by decide), ProverX64V3Clmul.Trace.eq_apply hT64 (by decide)] at h1
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    omega
  rw [hs1] at hpc2
  have L2 : LSt c 16 X [(0, 16), (176, 184)] st1.data σ st2.data :=
    L1.rebase.walk hm2 hwf1 rfl rfl rfl hwi2 hko2 (by simp) (by simp) (r' := 16) hsp2 (keepR_rbp hkr)
  have kr2 := keepR_get hkr hm2 (m := st1.data) fun _ ↦ rfl
  have hb2 : WordAt st2.data.dmem (c.base + BitVec.ofNat 64 176) 8 (128 * T) := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm2.bytesAt_write (r := 0) (o := 176) (n := 8) rfl
      (by decide) (wroteAt_get wb))
    rwa [hbyt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  refine (alloc_run hp hSi hpm L2.rebase hT1 hT57 hpc2 ((hm2.regs .rdx _ hdx).trans hbyt)
    ((hm2.regs .r12 _ h12).trans hthr) ?_).mono fun st3 h3 ↦ ?_
  · rw [show reg st2.data .r15 = env1.load 1 8 8 from hm2.regs .r15 _ h15,
      show reg st2.data .r14 = env1.load 1 0 8 from hm2.regs .r14 _ h14, e1, e2, ← BitVec.ofNat_add, hTT,
      Nat.add_comm]
  rcases h3 with h3 | ⟨hpc3, p, σ', L3, hsl, hlive, hth, hoff, hbx3, hcap⟩
  · exact .inl (layer_up h3 (q1.trans q2))
  have L12 := L1.trans L2
  have up : ∀ {o v : Nat}, o + 8 ≤ 74480 → 16 ≤ o → (o + 8 ≤ 176 ∨ 184 ≤ o) → (o + 8 ≤ 11472 ∨ 11480 ≤ o) →
      (o + 8 ≤ 112 ∨ 120 ≤ o) → (o + 8 ≤ 208 ∨ 216 ≤ o) →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 v →
      WordAt st3.data.dmem (c.base + BitVec.ofNat 64 o) 8 v := fun ho h1 h2 h3 h4 h5 hw ↦ by
    refine (L2.trans L3).word ho (fun i hi ab hab ↦ ?_) hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  refine .inr ⟨hpc3, p, σ', ⟨?_, hsl, hlive, fun q hq ↦ ?_, hth, hbx3.trans ((kr2 .rbx (by simp)).trans hbx1),
    ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun e he ↦ ?_, ?_, hcap⟩⟩
  · have L := L12.trans L3
    refine ⟨L.fr, L.off, L.rsp, L.df, L.rbp, L.stk, L.rt, L.keep, by simp, fun j hj ho ↦ L.frame j hj fun ab hab ↦ ho ab ?_, L.hole⟩
    exact (by decide : ∀ ab ∈ [(0, 16), (1024, 1032), (1264, 1280), (1800, 1808), (3024, 3048), (49872, 49904)] ++
      [(0, 16), (176, 184)] ++ [(0, 16), (11472, 11480), (112, 120), (208, 216)], ab ∈ suDirty) ab hab
  · obtain ⟨h1, h2, h3⟩ := hoff q hq
    refine ⟨h1, h2, fun hm ↦ h3 ?_⟩
    exact hm2.kept_ro hwf1 q (hm1.kept_ro hwf0 q hm)
  · refine up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have := hword (by decide) w1
    have hlg : (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]).load 1 64 1 = BitVec.ofNat 64 lg :=
      eval_load (r := 1) H.lgW.1
    have h64 := H.lgW.2
    rwa [show nbS.eval (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]) =
      BitVec.ofNat 64 (2 ^ lg / 512) from by
        show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32
          ((LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]).load 1 64 1))) (BitVec.ofNat 64 9) = _
        rw [hlg, show UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 lg) = BitVec.ofNat 64 lg from by
          clear * - h64
          interval_cases lg <;> decide, ProverX64V3Clmul.Trace.shl_apply _ _ h64, Nat.mul_one,
          ProverX64V3Clmul.Trace.shr_apply (Nat.pow_lt_pow_right (by decide) h64) _ (by decide),
          show (2 : Nat) ^ 9 = 512 from rfl],
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
        (Nat.pow_lt_pow_right (by decide) h64))] at this
  · refine up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have := hword (by decide) w2
    rwa [show (Sym.load 1 80 8).eval (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]) =
      BitVec.ofNat 64 wr from eval_load (r := 1) H.wrW, BitVec.toNat_ofNat] at this
  · refine up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have := hword (by decide) w7
    rwa [show (Sym.load 0 360 8).eval (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]) = W from by
      refine (eval_load (r := 0) H.wW).trans ?_
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this
  · refine up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have := hword (by decide) w8
    rwa [show (Sym.reg .r13).eval (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]) =
      BitVec.ofNat 64 nw from H.r13, BitVec.toNat_ofNat] at this
  · exact up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hptr (v := 1264) (by decide) w9)
  · refine up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    have := hword (by decide) w10
    rwa [show (Sym.reg .r14).eval (LEnv st.data c [(q, 88), (addrOf topologyLabel, 20)] [1, 2]) =
      c.base + BitVec.ofNat 64 49872 from H.r14] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hptr (v := 1800) (by decide) w3)
    · exact up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hptr (v := 1024) (by decide) w4)
    · exact up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hptr (v := 1104) (by decide) w5)
    · exact up (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hptr (v := 2448) (by decide) w6)
  · refine L3.word (by decide) (fun i hi ab hab ↦ ?_) hb2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> simp only <;> omega

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.setup_run

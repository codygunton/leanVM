module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Hints.Hole
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Hints.RunKit
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import ProverAsm.Runtime.X64.CallRule
public meta import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::new` (x86-64)

`<cpu::hints::Index>::new`, ingested as `ProverX64V3Clmul.Execute.IndexNew`, writes `Index.new` to
`out` (RDI): sixteen empty slots and sixteen zero tags. Its blocks:

- `b0`: three pushes (R14, RBX, RAX), `out` to R14, `malloc(256)` through its GOT slot;
- `b1`: the test of the result, to `b5` (`handle_error`, a stop entry) on `0`;
- `b2`: the 16 slots `(0, 0)` stored in the block (RBX), `calloc(16, 1)` through its GOT slot;
- `b3`: the test of the result, to `b6` (`handle_error`) on `0`;
- `b4`: the two vectors' headers and the length `0` at `out`, the pops, `ret`.

`b7` to `b9` are the unwinding path, which no contract reaches.

`index_new_spec` is `IndexNewSpec`, from `malloc`'s and `calloc`'s contracts. The run's effect on
the runtime is a `KeccakGkr.Frame` from the entry, built in turn: the pushes, `malloc`, the slots'
stores, `calloc`, the header's stores. The environments name region 0 the 32 bytes below the
entry's RSP and the return address, region 1 `out`; while the slots are stored, region 2 the block
and region 3 `calloc`'s GOT slot.
-/

namespace ProverX64V3Clmul.Hints.IndexNewProof

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.IndexNew
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints

@[expose] public section

/-- At entry: region 0 the frame, region 1 `out`, region 2 `malloc`'s GOT slot. -/
def entryS : SState :=
  (init [40, 56, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] [] []
    [(.label "malloc@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "malloc")

/-- At an allocator's return: RSP below the pushes, `out` in R14. -/
def tstS : SState := init [40, 56] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- At the slots' stores: the block (RAX) region 2, `calloc`'s GOT slot region 3. -/
def fillS : SState :=
  (init [40, 56, 256, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rax, .ptr 2 0)] [] []
    [(.label "calloc@GOTPCREL", 3, 0)]).withKnownBytes 3 0 8 (.label "calloc")

/-- `alloc::raw_vec::handle_error`. -/
def handleError : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- The callee-saved registers the function does not touch. -/
def untouched : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- The test of RAX against `0`. -/
def raxZero : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

end

set_option Elab.async false

sym_part head := exec b0 entryS
sym_part tst1 := exec b1 tstS
sym_part fill := exec b2 fillS
sym_part tst2 := exec b3 tstS
sym_part fin := exec b4 tst2.out
sym_part fail1 := exec b5 tst1.out
sym_part fail2 := exec b6 tst2.out

public section

/-- The blocks that call through the GOT store to none of its slots. -/
theorem head_ro : exec b0 { entryS with roRegions := [2] } = some ({ head.out with roRegions := [2] }, head.exit) ∧
    head.out.roRegions = [] := by
  decide +kernel
theorem fill_ro : exec b2 { fillS with roRegions := [3] } = some ({ fill.out with roRegions := [3] }, fill.exit) ∧
    fill.out.roRegions = [] := by
  decide +kernel

theorem head_exit : head.exit = .call "malloc" := by decide +kernel
theorem head_mem : head.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩,
    ⟨0, 24, 8, .reg .r14⟩] := by decide +kernel
theorem head_regs : head.out.reg .rsp = some (.ptr 0 0) ∧ head.out.reg .rdi = some (.lit 256) ∧
    head.out.reg .r14 = some (.ptr 1 0) ∧
    ∀ q ∈ Reg64.rbx :: untouched, head.out.reg q = some (.reg q) := by decide +kernel

theorem head_push : (∀ i < 8, findWrite 0 (16 + i) head.out.mem = some (.reg .rbx, i)) ∧
    ∀ i < 8, findWrite 0 (24 + i) head.out.mem = some (.reg .r14, i) := by decide +kernel

theorem tst1_exit : tst1.exit = .cond raxZero label_6 := by decide +kernel
theorem tst1_mem : tst1.out.mem = [] := by decide +kernel
theorem tst1_regs : tst1.out.reg .rsp = some (.ptr 0 8) ∧ tst1.out.reg .r14 = some (.ptr 1 0) ∧
    ∀ q ∈ Reg64.rax :: Reg64.rbx :: untouched, tst1.out.reg q = some (.reg q) := by decide +kernel

theorem fill_exit : fill.exit = .call "calloc" := by decide +kernel
theorem fill_regs : fill.out.reg .rsp = some (.ptr 0 0) ∧ fill.out.reg .rdi = some (.lit 16) ∧
    fill.out.reg .rsi = some (.lit 1) ∧ fill.out.reg .rbx = some (.ptr 2 0) ∧
    fill.out.reg .r14 = some (.ptr 1 0) ∧ ∀ q ∈ untouched, fill.out.reg q = some (.reg q) := by
  decide +kernel
/-- Every slot's key and exponent bytes are bytes of a store of `0`. -/
theorem fill_zero : ∀ j < 16, ∀ i < 12,
    (findWrite 2 (16 * j + i) fill.out.mem).map Prod.fst = some (.lit 0) := by
  decide +kernel
/-- The stores: the return address at region 0's start, and the block's bytes. -/
theorem fill_where : ∀ w ∈ fill.out.mem, (w.r = 0 ∧ w.off = 0 ∧ w.n = 8) ∨ (w.r = 2 ∧ w.off + w.n ≤ 256) := by
  decide +kernel

theorem tst2_exit : tst2.exit = .cond raxZero label_2 := by decide +kernel

theorem fin_exit : fin.exit = .ret (.load 0 32 8) := by decide +kernel
theorem fin_mem : fin.out.mem = [⟨1, 48, 8, .lit 0⟩, ⟨1, 40, 8, .lit 16⟩, ⟨1, 32, 8, .reg .rax⟩,
    ⟨1, 24, 8, .lit 16⟩, ⟨1, 16, 8, .lit 16⟩, ⟨1, 8, 8, .reg .rbx⟩, ⟨1, 0, 8, .lit 16⟩] := by
  decide +kernel
theorem fin_regs : fin.out.reg .rsp = some (.ptr 0 40) ∧ fin.out.reg .rbx = some (.load 0 16 8) ∧
    fin.out.reg .r14 = some (.load 0 24 8) ∧ ∀ q ∈ untouched, fin.out.reg q = some (.reg q) := by
  decide +kernel

/-- The header's words. -/
theorem fin_w : (∀ i < 8, findWrite 1 (0 + i) fin.out.mem = some (.lit 16, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) fin.out.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) fin.out.mem = some (.lit 16, i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) fin.out.mem = some (.lit 16, i)) ∧
    (∀ i < 8, findWrite 1 (32 + i) fin.out.mem = some (.reg .rax, i)) ∧
    (∀ i < 8, findWrite 1 (40 + i) fin.out.mem = some (.lit 16, i)) ∧
    ∀ i < 8, findWrite 1 (48 + i) fin.out.mem = some (.lit 0, i) := by decide +kernel
theorem fin_where : ∀ w ∈ fin.out.mem, w.r = 1 ∧ w.off + w.n ≤ 56 := by decide +kernel

theorem fail1_exit : fail1.exit = .call handleError := by decide +kernel
theorem fail2_exit : fail2.exit = .call handleError := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b5Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b6Offset := by decide +kernel
theorem fail1_rdi : fail1.out.reg .rdi = some (.lit 8) := by decide +kernel
theorem fail2_rdi : fail2.out.reg .rdi = some (.lit 1) := by decide +kernel
theorem saved_list : ∀ q ∈ Reg64.rbx :: Reg64.r14 :: untouched, calleeSaved q = true := by decide
theorem mem_saved_list (q : Reg64) (h : calleeSaved q = true) :
    q ∈ Reg64.rbx :: Reg64.r14 :: untouched := by
  cases q <;> simp_all [untouched, calleeSaved]
theorem malloc_rt : ("malloc" : Label) ∈ runtimeSyms := by decide
theorem calloc_rt : ("calloc" : Label) ∈ runtimeSyms := by decide

end

/-! ## Facts about memory and the runtime -/

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Bytes all `0` hold the word `0`. -/
theorem wordAt_zero {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0) : WordAt d a n 0 := by
  refine ⟨fun i hi ↦ by rw [h i hi]; rfl, ?_⟩
  unfold wordOf
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [h i (List.mem_range.mp hi)]
  simp

/-- A runtime GOT slot's bytes, from `GotSlots`. -/
theorem got_byte {σ : RtState} {d : DataMem} (hg : GotSlots σ d) {l : Label} (hl : l ∈ runtimeSyms)
    {i : Nat} (hi : i < 8) :
    d.get? (gotAddr l + BitVec.ofNat 64 i) = some (byteOf (Kraken.label! l).toBitVec i) := by
  rw [get?_of_wordAt (hg.1 l hl).1 hi, byteOf_eq']

omit [Kraken.Labels] in
/-- A byte of the `n` bytes from `p` is one of them. -/
theorem eq_add_of_inRange {p q : BitVec 64} {n : Nat} (h : InRange p n q) :
    q = p + BitVec.ofNat 64 (q - p).toNat ∧ (q - p).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

/-- `k` bytes from `a` the runtime does not own in `σ`, data memory in `m`, not wrapping. -/
def Solid (σ : RtState) (m : MachineData) (a : BitVec 64) (k : Nat) : Prop :=
  NoWrap a k ∧ ∀ i < k, (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (a + BitVec.ofNat 64 i)

/-- A run that gives the runtime nothing keeps a range solid. -/
theorem Solid.frame {rt : Runtime} {σ σ' : RtState} {W : BitVec 64 → Prop} {m m' : MachineData}
    {a : BitVec 64} {k : Nat} (hs : Solid σ m a k) (hf : Frame rt σ σ' W (fun _ ↦ False) m m') :
    Solid σ' m' a k := by
  refine ⟨hs.1, fun i hi ↦ ⟨hf.kept_at (hs.2 i hi).1 (hs.2 i hi).2 id, fun ho ↦ ?_⟩⟩
  rcases hf.2.2.2.2.1 _ ho with h | h | h
  · exact (hs.2 i hi).2 h
  · exact not_isNone_of_isSome (hs.2 i hi).1 h
  · exact h

omit [Kraken.Labels] in
/-- **A block an allocator handed out is apart from a solid range** at its call. -/
theorem Solid.apart {S : Nat} {σ σ' : RtState} {m m' : MachineData} {p a : BitVec 64} {n k : Nat}
    (hh : Handed S σ σ' (fun _ ↦ False) m m' p n) (hn : 0 < n) (hs : Solid σ m a k) (hk : 0 < k) :
    Apart p n a k :=
  apart_of_notIn hn hk hh.2.1 fun i hi hin ↦ by
    obtain ⟨he, hj⟩ := eq_add_of_inRange hin
    have := (hh.2.2 _ hj).1
    rw [← he] at this
    rcases this with h | h | h
    · exact (hs.2 i hi).2 h
    · exact not_isNone_of_isSome (hs.2 i hi).1 h
    · exact h

omit [Kraken.Labels] in
/-- A handed-out block is solid after the call. -/
theorem Solid.of_handed {S : Nat} {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64} {n : Nat}
    {G : BitVec 64 → Prop} (hh : Handed S σ σ' G m m' p n) : Solid σ' m' p n :=
  ⟨hh.2.1, fun i hi ↦ ⟨hh.1 i hi, (hh.2.2 i hi).2.1⟩⟩

/-- **At the function's return**, its `RtPost`, where each write is on its scratch stack, the
runtime's, unmapped, or given, and the given bytes stay data memory (`hk`). -/
theorem rtPost_of_frame {rt : Runtime} {S : Nat} {σ σ' : RtState} {W G : BitVec 64 → Prop}
    {m m' : MachineData} (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Frame rt σ σ' W G m m')
    (hW : ∀ p, W p → scratch m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ G p)
    (hk : ∀ p, G p → ¬ σ.own p → (m.dmem.get? p).isSome = true → (m'.dmem.get? p).isSome = true) :
    RtPost rt S σ σ' G m m' :=
  ⟨⟨hs, fun p hp hm ↦ (Classical.em (G p)).elim (fun hg ↦ hk p hg (fun h ↦ hp (.inl h)) hm) fun hg ↦ hf.kept_at hm (fun h ↦ hp (.inl h)) hg⟩, hf.2.1, hf.2.2.1, fun p hp ↦ hf.2.2.2.1 p fun h ↦ hp (by
      rcases h with h | h | h | h
      · exact .inl h
      · rcases hW p h with h | h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))), hf.2.2.2.2.1, hf.2.2.2.2.2⟩

/-- **A block handed out by an allocator inside a run**, as the whole run hands it out: the bytes
the allocator took were the runtime's or unmapped at the run's start, and none is the runtime's at
its end; none is on the run's stack, which is solid at its start. -/
theorem handed_lift {rt : Runtime} {S T : Nat} {σ σa σb σ' : RtState} {W W' G' : BitVec 64 → Prop}
    {m ma mb m' : MachineData} {p : BitVec 64} {n : Nat}
    (hh : Handed S σa σb (fun _ ↦ False) ma mb p n) (hf : Frame rt σ σa W (fun _ ↦ False) m ma)
    (hf2 : Frame rt σb σ' W' G' mb m') (hG : ∀ i < n, ¬ G' (p + BitVec.ofNat 64 i))
    (hsr : ∀ q, scratchRet m T q → (m.dmem.get? q).isSome ∧ ¬ σ.own q) :
    Handed T σ σ' (fun _ ↦ False) m m' p n := by
  have hpre : ∀ i < n, σ.own (p + BitVec.ofNat 64 i) ∨ (m.dmem.get? (p + BitVec.ofNat 64 i)).isNone :=
    fun i hi ↦ by
      rcases (hh.2.2 i hi).1 with h | h | h
      · rcases hf.2.2.2.2.1 _ h with h | h | h
        · exact .inl h
        · exact .inr h
        · exact h.elim
      · exact (hf.none_at h).imp_left fun h ↦ h.elim id False.elim
      · exact h.elim
  refine ⟨fun i hi ↦ hf2.kept_at (hh.1 i hi) (hh.2.2 i hi).2.1 (hG i hi), hh.2.1, fun i hi ↦ ⟨(hpre i hi).imp_right .inl, ?_, ?_⟩⟩
  · intro ho
    rcases hf2.2.2.2.2.1 _ ho with h | h | h
    · exact (hh.2.2 i hi).2.1 h
    · exact not_isNone_of_isSome (hh.1 i hi) h
    · exact hG i hi h
  · intro hq
    obtain ⟨hm, ho⟩ := hsr _ hq
    rcases hpre i hi with h | h
    · exact ho h
    · exact not_isNone_of_isSome hm h

theorem raxZero_eval (m : MachineData) (regions : List (BitVec 64 × Nat)) (vars : Nat → BitVec 64)
    (ret : BitVec 64) :
    raxZero.eval (Env.ofMachine m regions vars ret) = (NativeRustcX64.reg m .rax == 0) := by
  simp [raxZero, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Env.ofMachine,
    NativeRustcX64.reg]

omit [Kraken.Labels] in
/-- A byte of a solid range, at an offset inside it. -/
theorem Solid.at {σ : RtState} {m : MachineData} {a q : BitVec 64} {n : Nat} (hs : Solid σ m a n)
    (hq : InRange a n q) : (m.dmem.get? q).isSome ∧ ¬ σ.own q := by
  obtain ⟨he, hj⟩ := eq_add_of_inRange hq
  rw [he]
  exact hs.2 _ hj

omit [Kraken.Labels] in
/-- Bytes below RSP inside the function's `j` bytes are on its caller-given scratch stack. -/
theorem scratch_of_below {m : MachineData} {S j n : Nat} {p : BitVec 64}
    (hS : S + j ≤ (rspOf m).toNat) (hn : n ≤ j) (h : InRange (rspOf m - BitVec.ofNat 64 j) n p) :
    scratch m (S + j) p := by
  unfold scratch InRange at *
  generalize rspOf m = r at *
  have := r.isLt
  have hj : j < 2 ^ 64 := by omega
  have hSj : S + j < 2 ^ 64 := by omega
  bv_omega

omit [Kraken.Labels] in
/-- A callee's scratch stack, `j` bytes below the function's RSP, is on the function's. -/
theorem scratch_of_scratch {m m' : MachineData} {S j : Nat} {p : BitVec 64}
    (hS : S + j ≤ (rspOf m).toNat) (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j)
    (h : scratch m' S p) : scratch m (S + j) p := by
  unfold scratch InRange at *
  rw [hr] at h
  generalize rspOf m = r at *
  have := r.isLt
  have hj : j < 2 ^ 64 := by omega
  have hSj : S + j < 2 ^ 64 := by omega
  bv_omega

omit [Kraken.Labels] in
/-- Two blocks handed out in turn, nothing taken back. -/
theorem liveSwap_two {σ σ' : RtState} {x y : Region} (h : σ'.live = x :: y :: σ.live) :
    LiveSwap σ σ' [] [y, x] := by
  intro b
  rw [h]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true]
  tauto

/-- The frame region's base. -/
theorem ptr0_eval {m0 m : MachineData} {rest : List (BitVec 64 × Nat)} {v : Nat → BitVec 64}
    {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (Env.ofMachine m ((stackBelow m0 32, 40) :: rest) v ret) =
      rspOf m0 - 32#64 + BitVec.ofNat 64 o := by
  show stackBelow m0 32 + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]
  rfl

end

/-! ## The function -/

public section

variable [Host] {C : RunCfg} {k : Nat}

/-- **`Index::new` under the run `C`**, `out` among the run's bytes. -/
theorem index_new_run (hC : C.OkW) (hp : Placed code k) {S : Nat} (hSb : C.rt.budget ≤ S) (σ : RtState) :
    C.FnS AllocAbort (S + indexNewFrame) (Kraken.label! indexNewLabel)
      (fun m ↦ IndexNewPre C.rt S σ m ∧ ∀ q, InRange (reg m .rdi) indexBytes q → C.Mine q) (IndexNewPost C.rt S σ) := by
  intro m ⟨hpre, hmo⟩ hstk
  obtain ⟨hrt, hdf, hheap⟩ := hpre
  rw [show Hints.indexNewLabel = entryLabel from rfl]
  rw [hp.label entry_at, entry_eq]
  replace hrt : RtPre C.rt (S + 32) σ m := hrt
  replace hheap : HeapOk σ m (S + 32) (reg m .rdi, 56) [] := hheap
  obtain ⟨-, homap, hdisj, hnown, hgapart⟩ := hheap
  have hst := hrt.1
  set out := reg m .rdi with hout
  have hS := hst.1
  have hrtop := hst.2.1
  have hr := (rspOf m).isLt
  have hr32 : (rspOf m - 32#64).toNat = (rspOf m).toNat - 32 := toNat_sub_of_le (by omega)
  have hrS : (rspOf m - BitVec.ofNat 64 (S + 32)).toNat = (rspOf m).toNat - (S + 32) := toNat_sub_of_le hS
  -- The disjointness the precondition gives, as numbers.
  have hdo : Apart (rspOf m - BitVec.ofNat 64 (S + 32)) (S + 32 + 8) out 56 :=
    List.rel_of_pairwise_cons hdisj.2 (List.mem_cons_self ..)
  have honw : NoWrap out 56 := hdisj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold Apart at hdo
  unfold NoWrap at honw
  rw [hrS] at hdo
  -- The solid ranges at entry: the frame, `out` and the GOT slots.
  have hsr : ∀ q, scratchRet m (S + 32) q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ by
    refine ⟨?_, hrt.2.2.2.1 q hq⟩
    obtain ⟨he, hj⟩ := eq_add_of_inRange hq
    rw [he]
    exact hst.2.2 _ hj
  have hfr_in : ∀ i < 40, scratchRet m (S + 32) (rspOf m - 32#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold scratchRet InRange
    bv_omega
  have sFrame : Solid σ m (rspOf m - 32#64) 40 :=
    ⟨by unfold NoWrap; omega, fun i hi ↦ hsr _ (hfr_in i hi)⟩
  have sOut : Solid σ m out 56 :=
    ⟨honw, fun i hi ↦ ⟨homap i hi, hnown _ ⟨_, List.mem_singleton_self _, by
      show (out + BitVec.ofNat 64 i - out).toNat < 56; bv_omega⟩⟩⟩
  have sGot : ∀ l ∈ runtimeSyms, Solid σ m (gotAddr l) 8 := fun l hl ↦
    ⟨(hrt.2.2.2.2.1.1 l hl).2.1, fun i hi ↦ ⟨(hrt.2.2.2.2.1.1 l hl).1.1 i hi,
      (hrt.2.2.2.2.1.1 l hl).2.2 i hi⟩⟩
  -- The run's bytes: the frame, `out`, the GOT slots.
  have iFrame : ∀ {d : DataMem} {ro : Prop}, C.Has d ro (stackBelow m 32) 40 := .of_mine fun i hi ↦ hC.stk_mine (hstk _ (hfr_in i hi))
  have iOut : ∀ {d : DataMem} {ro : Prop}, C.Has d ro out 56 := .of_mine fun i hi ↦ hmo _ (inRange_lt hi)
  have aGotFrame : ∀ l ∈ runtimeSyms, Apart (rspOf m - 32#64) 40 (gotAddr l) 8 := fun l hl ↦
    apart_of_notIn (by decide) (by decide) sFrame.1 fun i hi hin ↦
      hrt.2.2.2.2.2 l hl i hi (by unfold InRange at hin; unfold scratchRet InRange; bv_omega)
  have aGotOut : ∀ l ∈ runtimeSyms, Apart out 56 (gotAddr l) 8 := fun l hl ↦
    apart_of_notIn (by decide) (by decide) honw fun i hi hin ↦ hgapart l hl i hi hin
  have aFrameOut : Apart (rspOf m - 32#64) 40 out 56 := by unfold Apart; rw [hr32]; omega
  have hgm := hrt.2.2.2.2.1
  -- The entry block: the pushes and `malloc`'s call.
  let ret1 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let env0 := Env.ofMachine m [(stackBelow m 32, 40), (out, 56), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    ret1
  have hwf0 : env0.WF := Env.wf_of
    ⟨⟨fun i hi ↦ (sFrame.2 i hi).1, sFrame.1⟩, ⟨homap, honw⟩,
      ⟨fun i hi ↦ ((sGot _ malloc_rt).2 i hi).1, (sGot _ malloc_rt).1⟩, trivial⟩ (by
    simp only [env0, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    exact ⟨⟨aFrameOut, aGotFrame _ malloc_rt⟩, aGotOut _ malloc_rt⟩)
  have hm0 : Match env0 entryS m := by
    have hb := match_ofMachine (m := m)
      (regions := [(stackBelow m 32, 40), (out, 56), (gotAddr "malloc", 8)])
      (vars := fun _ ↦ 0) (ret := ret1) (sregions := [40, 56, 8])
      (known := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "malloc@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨(BitVec.sub_add_cancel _ 32#64).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "malloc")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using got_byte hgm malloc_rt hi
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine run_blkRo hC.toOk [2] hk0 head_ro hwf0 rfl (.cons iFrame (.cons iOut (.cons (hC.has_got malloc_rt (by decide) (by decide)) .nil)))
    (fun _ _ ↦ rfl) rfl hm0 fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [head_exit] at hpc1
  obtain ⟨hrsp1, hrdi1, hr14_1, hkr1⟩ := head_regs
  have ersp1 : rspOf st1.data = rspOf m - 32#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]; exact BitVec.add_zero _
  have hso1 : SameOutside m.dmem st1.data.dmem (InRange (rspOf m - 32#64) 32) := by
    intro q hq
    refine hm1.get?_mem0 hwf0 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    have := stackBelow_toNat (m0 := m) (F := 32) (by omega)
    rw [head_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;> simp only at h1 h2 <;>
      bv_omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hpre1 : RtPre C.rt S σ st1.data := RtPre.of_push (j := 32) hrt ersp1 hk1 hso1
  have F01 : Frame C.rt σ σ (InRange (rspOf m - 32#64) 32) (fun _ ↦ False) m st1.data :=
    Frame.of_writes hrt hk1 hso1 fun p hp ↦ by unfold scratchRet; unfold InRange at hp ⊢; bv_omega
  have hh01 : HoleKept m st1.data :=
    holeKept_of_writes hrt hso1 fun p hp ↦ by unfold scratchRet; unfold InRange at hp ⊢; bv_omega
  have hb0 : env0.regions[0]? = some (stackBelow m 32, 40) := rfl
  have hpbx : KeccakF.WordAt st1.data.dmem (stackBelow m 32 + BitVec.ofNat 64 16) (reg m .rbx) :=
    hm1.bytesAt_write hb0 (by decide) head_push.1
  have hp14 : KeccakF.WordAt st1.data.dmem (stackBelow m 32 + BitVec.ofNat 64 24) (reg m .r14) :=
    hm1.bytesAt_write hb0 (by decide) head_push.2
  have erdi1 : (reg st1.data .rdi).toNat = 256 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm1.regs _ _ hrdi1]; rfl
  -- `malloc(256)`.
  refine Cfg.call_thenR hpc1 (hC.malloc S hSb σ) ⟨⟨hpre1, by rw [erdi1]; decide, (by call_rule hdf1.trans hdf.df)⟩,
    hstk.below ersp1 le_rfl hS hrtop⟩ fun st2 hpc2 hrsp2 ⟨⟨σ1, hal⟩, hdf2⟩ ↦ ?_
  rw [erdi1] at hal
  obtain ⟨hpost1, hres, hh12⟩ := hal
  have F12 := Frame.of_post hpost1
  have hsv1 := hpost1.1
  have ersp2 : rspOf st2.data = rspOf m - 32#64 + 8#64 := by rw [hrsp2, ersp1]
  have er14_2 : reg st2.data .r14 = out := by
    show st2.data.regs.get64 .r14 = _
    rw [hsv1.1 .r14 rfl]
    show st1.data.regs.get64 .r14 = _
    rw [hm1.regs _ _ hr14_1]; exact BitVec.add_zero _
  have eu2 : ∀ q ∈ Reg64.rbx :: untouched, reg st2.data q = reg m q := fun q hq ↦ by
    show st2.data.regs.get64 q = _
    rw [hsv1.1 q (saved_list q (List.mem_cons.mpr (by
      rcases List.mem_cons.mp hq with h | h <;> simp_all)))]
    exact hm1.regs _ _ (hkr1 q hq)
  have F02 : Frame C.rt σ σ1 _ (fun _ ↦ False) m st2.data := (F01.trans F12).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have hk02 : ∀ q, (m.dmem.get? q).isSome = true → ¬ σ.own q → (st2.data.dmem.get? q).isSome = true := fun q h ho ↦
    F02.kept_at h ho id
  -- The test of `malloc`'s result.
  let ret5 := (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  let env1 := Env.ofMachine st2.data [(stackBelow m 32, 40), (out, 56)] (fun _ ↦ 0) ret5
  have hwf1 : env1.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hk02 _ (sFrame.2 i hi).1 (sFrame.2 i hi).2, sFrame.1⟩, ⟨fun i hi ↦ hk02 _ (homap i hi) (sOut.2 i hi).2, honw⟩, trivial⟩
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact aFrameOut)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm2 : Match env1 tstS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨ersp2, er14_2.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hk1' : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc2' : st2.pc = Host.addrOf (k + b1Offset) := by rw [hpc2, Nat.add_assoc, b0_next]
  refine run_blk hC.toOk hk1' tst1.run hwf1 (.cons iFrame (.cons iOut .nil))
    (fun _ h ↦ by rw [tst1_exit] at h; cases h) hpc2' hm2 fun st3 hm3 hpc3 hdf3 ↦ ?_
  rw [tst1_exit] at hpc3
  simp only [PcOk] at hpc3
  have ht : raxZero.eval env1 = (reg st2.data .rax == 0) := raxZero_eval _ _ _ _
  rw [ht] at hpc3
  rcases hres with ⟨h0, -⟩ | ⟨hne, hh1, -, hlive1⟩
  · -- `malloc` failed: on to `handle_error`.
    replace hpc3 : st3.pc = Host.addrOf (k + b5Offset) := by
      simp only [h0, beq_self_eq_true, ↓reduceIte] at hpc3
      rw [hpc3, hp.label label_6_at, label_6_eq]
    have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine run_blk hC.toOk hk5 fail1.run hwf1 (.cons iFrame (.cons iOut .nil)) (fun _ _ ↦ rfl) hpc3 hm3 fun st4 hm4 hpc4 _ ↦ .done _ (.inr ?_)
    rw [fail1_exit] at hpc4
    exact .of_raw hpc4.1 fun h ↦ absurd ((hm4.regs .rdi _ fail1_rdi).symm.trans h) (show BitVec.ofNat 64 8 ≠ 0 by decide)
  -- `malloc` succeeded: the block `buf`.
  set buf := reg st2.data .rax with hbuf
  replace hpc3 : st3.pc = Host.addrOf (k + b2Offset) := by
    simp only [beq_iff_eq, hne, ↓reduceIte] at hpc3
    rw [hpc3, Nat.add_assoc, b1_next]
  obtain ⟨hrsp3, hr14_3, hkr3⟩ := tst1_regs
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf1 tst1_mem
  have e3 : ∀ q ∈ Reg64.rax :: Reg64.rbx :: untouched, reg st3.data q = reg st2.data q :=
    fun q hq ↦ hm3.regs _ _ (hkr3 q hq)
  have ersp3 : rspOf st3.data = rspOf m - 32#64 + 8#64 := hm3.regs _ _ hrsp3
  have er14_3 : reg st3.data .r14 = out := (hm3.regs _ _ hr14_3).trans (BitVec.add_zero _)
  have hmap3 : ∀ q, (st2.data.dmem.get? q).isSome → (st3.data.dmem.get? q).isSome := fun q h ↦ by
    rw [hd3]; exact h
  have hgs2 := hpost1.2.2.2.2.2.1
  have sFrame1 := sFrame.frame F01
  have sOut1 := sOut.frame F01
  have aFrameBuf : Apart (rspOf m - 32#64) 40 buf 256 :=
    apart_symm (Solid.apart hh1 (by decide) sFrame1 (by decide))
  have aOutBuf : Apart out 56 buf 256 := apart_symm (Solid.apart hh1 (by decide) sOut1 (by decide))
  have hmem1 : ((buf, 256) : BitVec 64 × Nat) ∈ σ1.live := hlive1 ▸ List.mem_cons_self
  have hgaBuf : GotApart buf 256 := hgs2.2.1 (buf, 256) hmem1
  have aBufGot : Apart buf 256 (gotAddr "calloc") 8 :=
    apart_of_notIn (by decide) (by decide) hh1.2.1 fun i hi ↦ hgaBuf _ calloc_rt i hi
  have sBuf : Solid σ1 st2.data buf 256 := Solid.of_handed hh1
  have iBuf : ∀ {ro : Prop}, C.Has st3.data.dmem ro buf 256 := by
    rw [hd3]; exact hC.has_live hpost1.2.1 hpost1.2.2.1 hmem1
  -- The slots' stores and `calloc`'s call.
  let ret2 := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  let env2 := Env.ofMachine st3.data
    [(stackBelow m 32, 40), (out, 56), (buf, 256), (gotAddr "calloc", 8)] (fun _ ↦ 0) ret2
  have hwf2 : env2.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hmap3 _ (hk02 _ (sFrame.2 i hi).1 (sFrame.2 i hi).2), sFrame.1⟩,
      ⟨fun i hi ↦ hmap3 _ (hk02 _ (homap i hi) (sOut.2 i hi).2), honw⟩, ⟨fun i hi ↦ hmap3 _ (hh1.1 i hi), hh1.2.1⟩,
      ⟨fun i hi ↦ hmap3 _ ((hgs2.1 _ calloc_rt).1.1 i hi), (sGot _ calloc_rt).1⟩, trivial⟩ (by
    simp only [env2, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    exact ⟨⟨aFrameOut, aFrameBuf, aGotFrame _ calloc_rt⟩, ⟨aOutBuf, aGotOut _ calloc_rt⟩, aBufGot⟩)
  have hm3' : Match env2 fillS st3.data := by
    have hb := match_ofMachine (m := st3.data)
      (regions := [(stackBelow m 32, 40), (out, 56), (buf, 256), (gotAddr "calloc", 8)])
      (vars := fun _ ↦ 0) (ret := ret2) (sregions := [40, 56, 256, 8])
      (known := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rax, .ptr 2 0)]) (labels := [])
      (bounds := []) (aliases := [(.label "calloc@GOTPCREL", 3, 0)]) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨ersp3, er14_3.trans (BitVec.add_zero _).symm,
        (e3 .rax (List.mem_cons_self ..)).trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 3) (off := 0) (n := 8) (v := .label "calloc")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval, hd3]
      using got_byte hgs2 calloc_rt hi
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine run_blkRo hC.toOk [3] hk2 fill_ro hwf2 rfl
    (.cons iFrame (.cons iOut (.cons iBuf (.cons (hC.has_got calloc_rt (by decide) (by decide)) .nil))))
    (fun _ _ ↦ rfl) hpc3 hm3' fun st4 hm4 hpc4 hdf4 ↦ ?_
  rw [fill_exit] at hpc4
  obtain ⟨hrsp4, hrdi4, hrsi4, hrbx4, hr14_4, hkr4⟩ := fill_regs
  have ersp4 : rspOf st4.data = rspOf m - 32#64 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hrsp4]; exact BitVec.add_zero _
  have hso4 : SameOutside st2.data.dmem st4.data.dmem
      (fun q ↦ InRange (rspOf m - 32#64) 8 q ∨ InRange buf 256 q) := by
    intro q hq
    rw [← hd3]
    refine hm4.get?_mem0 hwf2 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    have := stackBelow_toNat (m0 := m) (F := 32) (by omega)
    have hbw := hh1.2.1
    unfold NoWrap at hbw
    rcases fill_where w hw with ⟨hr, ho, hn⟩ | ⟨hr, hle⟩
    · rw [hr] at hbs
      cases hbs
      left
      unfold InRange
      rw [ho, hn] at h2
      rw [ho] at h1
      bv_omega
    · rw [hr] at hbs
      cases hbs
      right
      rw [Sym.inRange_iff hbw]
      omega
  have hk24 : Kept st2.data.dmem st4.data.dmem := hd3 ▸ hm4.kept hwf2
  have sFrame2 := sFrame1.frame F12
  have Ft2 : Frame C.rt σ1 σ1 (fun _ ↦ False) (fun _ ↦ False) st2.data st2.data :=
    ⟨fun _ _ h ↦ h, hpost1.2.1, hpost1.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, hgs2, ⟨rfl, rfl⟩⟩
  have hW4own : ∀ q, (InRange (rspOf m - 32#64) 8 q ∨ InRange buf 256 q) → ¬ σ1.own q := by
    rintro q (hq | hq)
    · exact (sFrame2.at (by unfold InRange at hq ⊢; omega)).2
    · exact (sBuf.at hq).2
  have hW4got : ∀ l ∈ runtimeSyms, ∀ i < 8,
      ¬ (InRange (rspOf m - 32#64) 8 (gotAddr l + BitVec.ofNat 64 i) ∨
        InRange buf 256 (gotAddr l + BitVec.ofNat 64 i)) := by
    rintro l hl i hi (h | h)
    · exact Apart.not_inRange (apart_symm (aGotFrame l hl)) (sGot l hl).1 sFrame.1 hi
        (by unfold InRange at h ⊢; omega)
    · exact hgaBuf l hl i hi h
  have Ft4 := Frame.ext Ft2 hk24 hso4 hW4own hW4got
  have hh24 : HoleKept st2.data st4.data := HoleKept.of_sameOutside hso4 fun q hq ↦
    hq.elim (fun hq ↦ (sFrame2.at (by unfold InRange at hq ⊢; omega)).1) fun hq ↦ (sBuf.at hq).1
  have Fs4 := (F12.trans Ft4).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have hpre4 : RtPre C.rt S σ1 st4.data :=
    RtPre.of_frame hpre1 Fs4 (ersp4.trans ersp1.symm) le_rfl fun _ h ↦ h.elim
  have erdi4 : (reg st4.data .rdi).toNat = 16 := by
    show (st4.data.regs.get64 .rdi).toNat = _
    rw [hm4.regs _ _ hrdi4]; rfl
  have ersi4 : (reg st4.data .rsi).toNat = 1 := by
    show (st4.data.regs.get64 .rsi).toNat = _
    rw [hm4.regs _ _ hrsi4]; rfl
  have erbx4 : reg st4.data .rbx = buf := by
    show st4.data.regs.get64 .rbx = _
    rw [hm4.regs _ _ hrbx4]; exact BitVec.add_zero _
  have er14_4 : reg st4.data .r14 = out := by
    show st4.data.regs.get64 .r14 = _
    rw [hm4.regs _ _ hr14_4]; exact BitVec.add_zero _
  -- The slots' bytes: the key's eight and the exponent's four of each are `0`.
  have hb2 : env2.regions[2]? = some (buf, 256) := rfl
  have hz4 : ∀ j < 16, ∀ i < 12, st4.data.dmem.get? (buf + BitVec.ofNat 64 (16 * j + i)) = some 0 :=
    fun j hj i hi ↦ by
      rw [hm4.mem 2 buf 256 hb2 _ (by omega)]
      unfold memByte
      have := fill_zero j hj i hi
      revert this
      cases findWrite 2 (16 * j + i) fill.out.mem with
      | none => intro h; cases h
      | some vt =>
        intro h
        obtain ⟨v, t⟩ := vt
        cases h
        simp [Sym.eval, byteOf]
  -- `calloc(16, 1)`.
  refine Cfg.call_thenR hpc4 (hC.calloc S hSb σ1) ⟨⟨hpre4, by rw [erdi4, ersi4]; decide,
    (by call_rule hdf4.trans (hdf3.trans hdf2))⟩, hstk.below ersp4 le_rfl hS hrtop⟩
    fun st5 hpc5 hrsp5 ⟨hcp, hdf5⟩ ↦ ?_
  obtain ⟨σ2, ⟨hpost2, hres2, hh45⟩, hzero⟩ := hcp
  rw [erdi4, ersi4] at hres2 hzero
  have hsv2 := hpost2.1
  have F45 := Frame.of_post hpost2
  have ersp5 : rspOf st5.data = rspOf m - 32#64 + 8#64 := by rw [hrsp5, ersp4]
  have er14_5 : reg st5.data .r14 = out := (hsv2.1 .r14 rfl).trans er14_4
  have hk05 : ∀ q, (m.dmem.get? q).isSome = true → ¬ σ.own q → (st5.data.dmem.get? q).isSome = true := fun q h ho ↦
    F45.kept_at (hk24 _ (hk02 _ h ho)) (fun h1 ↦ (F02.2.2.2.2.1 q h1).elim ho fun h2 ↦ h2.elim (not_isNone_of_isSome h) id) id
  -- The test of `calloc`'s result.
  let ret6 := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let env3 := Env.ofMachine st5.data [(stackBelow m 32, 40), (out, 56)] (fun _ ↦ 0) ret6
  have hwf3 : env3.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hk05 _ (sFrame.2 i hi).1 (sFrame.2 i hi).2, sFrame.1⟩, ⟨fun i hi ↦ hk05 _ (homap i hi) (sOut.2 i hi).2, honw⟩, trivial⟩
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact aFrameOut)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm5 : Match env3 tstS st5.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨ersp5, er14_5.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc5' : st5.pc = Host.addrOf (k + b3Offset) := by rw [hpc5, Nat.add_assoc, b2_next]
  refine run_blk hC.toOk hk3 tst2.run hwf3 (.cons iFrame (.cons iOut .nil))
    (fun _ h ↦ by rw [tst2_exit] at h; cases h) hpc5' hm5 fun st6 hm6 hpc6 hdf6 ↦ ?_
  rw [tst2_exit] at hpc6
  simp only [PcOk] at hpc6
  have ht2 : raxZero.eval env3 = (reg st5.data .rax == 0) := raxZero_eval _ _ _ _
  rw [ht2] at hpc6
  rcases hres2 with ⟨h0, -⟩ | ⟨hne2, hh2, -, hlive2⟩
  · -- `calloc` failed: on to `handle_error`.
    replace hpc6 : st6.pc = Host.addrOf (k + b6Offset) := by
      simp only [h0, beq_self_eq_true, ↓reduceIte] at hpc6
      rw [hpc6, hp.label label_2_at, label_2_eq]
    have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine run_blk hC.toOk hk6 fail2.run hwf3 (.cons iFrame (.cons iOut .nil)) (fun _ _ ↦ rfl) hpc6 hm6 fun st7 hm7 hpc7 _ ↦ .done _ (.inr ?_)
    rw [fail2_exit] at hpc7
    exact .of_raw hpc7.1 fun h ↦ absurd ((hm7.regs .rdi _ fail2_rdi).symm.trans h) (show BitVec.ofNat 64 1 ≠ 0 by decide)
  -- `calloc` succeeded: the tags' block `tags`; the header's stores and the return.
  set tags := reg st5.data .rax with htags
  replace hpc6 : st6.pc = Host.addrOf (k + b4Offset) := by
    simp only [beq_iff_eq, hne2, ↓reduceIte] at hpc6
    rw [hpc6, Nat.add_assoc, b3_next]
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine run_blk hC.toOk hk4 fin.run hwf3 (.cons iFrame (.cons iOut .nil))
    (fun _ h ↦ by rw [fin_exit] at h; cases h) hpc6 hm6 fun st7 hm7 hpc7 hdf7 ↦ .done _ (.inl ?_)
  rw [fin_exit] at hpc7
  simp only [PcOk] at hpc7
  obtain ⟨hrsp7, hrbx7, hr14_7, hkr7⟩ := fin_regs
  -- The run's effect, as `Frame`s: from `malloc`'s return, from its call, from the entry.
  have hso7 : SameOutside st5.data.dmem st7.data.dmem (InRange out 56) := by
    intro q hq
    refine hm7.get?_mem0 hwf3 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    obtain ⟨hr, hle⟩ := fin_where w hw
    rw [hr] at hbs
    cases hbs
    rw [Sym.inRange_iff honw]
    omega
  have hk57 : Kept st5.data.dmem st7.data.dmem := hm7.kept hwf3
  have Ft5 := (Ft4.trans F45).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have Fs5 := (F12.trans Ft5).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have Fm5 := (F01.trans Fs5).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have sOut5 := sOut.frame Fm5
  have hW7own : ∀ q, InRange out 56 q → ¬ σ2.own q := fun q hq ↦ (sOut5.at hq).2
  have hW7got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange out 56 (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi ↦ hgapart l hl i hi
  have Ft7 := Frame.ext Ft5 hk57 hso7 hW7own hW7got
  have hh57 : HoleKept st5.data st7.data :=
    HoleKept.of_sameOutside hso7 fun q hq ↦ (sOut5.at hq).1
  have Fm7 := Frame.ext Fm5 hk57 hso7 hW7own hW7got
  have F57 := Frame.ext (rt := C.rt) (σ0 := σ2) (W0 := fun _ ↦ False) (G := fun _ ↦ False)
    ⟨fun _ _ h ↦ h, hpost2.2.1, hpost2.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, hpost2.2.2.2.2.2.1, ⟨rfl, rfl⟩⟩
    hk57 hso7 hW7own hW7got
  -- The frame's bytes from the entry's RSP - 24 up (the pushes and the return address) are
  -- none of the writes but the pushes.
  have hoff : ∀ j, 8 ≤ j → j < 40 →
      ¬ scratch st1.data S (rspOf m - 32#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange (rspOf m - 32#64) 8 (rspOf m - 32#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange buf 256 (rspOf m - 32#64 + BitVec.ofNat 64 j) ∧
      ¬ scratch st4.data S (rspOf m - 32#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange out 56 (rspOf m - 32#64 + BitVec.ofNat 64 j) := by
    intro j hj8 hj40
    refine ⟨?_, ?_, Apart.not_inRange aFrameBuf sFrame.1 hh1.2.1 hj40,
      ?_, Apart.not_inRange aFrameOut sFrame.1 honw hj40⟩
    · unfold scratch InRange; rw [ersp1]; bv_omega
    · unfold InRange; bv_omega
    · unfold scratch InRange; rw [ersp4]; bv_omega
  -- The pushed registers and the return address, at `calloc`'s return.
  have hpush5 : ∀ j, 8 ≤ j → j < 40 → st5.data.dmem.get? (rspOf m - 32#64 + BitVec.ofNat 64 j) =
      st1.data.dmem.get? (rspOf m - 32#64 + BitVec.ofNat 64 j) := fun j hj8 hj40 ↦ by
    have hs := sFrame1.2 j hj40
    have := hoff j hj8 hj40
    obtain ⟨n1, n2, n3, n4, -⟩ := hoff j hj8 hj40
    exact Fs5.get_eq hs.2 (fun h ↦ h.elim n1 fun h ↦ h.elim
      (fun h ↦ h.elim id fun h ↦ h.elim n2 n3) n4) id hs.1
  have hret5 : ∀ j < 8, st5.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have he : rspOf m + BitVec.ofNat 64 j = rspOf m - 32#64 + BitVec.ofNat 64 (32 + j) := by
      bv_omega
    have hs := sFrame.2 (32 + j) (by omega)
    obtain ⟨n1, n2, n3, n4, -⟩ := hoff (32 + j) (by omega) (by omega)
    have hp : ¬ InRange (rspOf m - 32#64) 32 (rspOf m - 32#64 + BitVec.ofNat 64 (32 + j)) := by
      unfold InRange; bv_omega
    rw [he]
    exact Fm5.get_eq hs.2 (fun h ↦ h.elim hp fun h ↦ h.elim n1 fun h ↦ h.elim
      (fun h ↦ h.elim id fun h ↦ h.elim n2 n3) n4) id hs.1
  -- The callee-saved registers at the return.
  have hbx5 : KeccakF.WordAt st5.data.dmem (stackBelow m 32 + BitVec.ofNat 64 16) (reg m .rbx) :=
    BytesAt.of_same hpbx fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [addr_add]
      exact hpush5 (16 + i) (by omega) (by omega)
  have h145 : KeccakF.WordAt st5.data.dmem (stackBelow m 32 + BitVec.ofNat 64 24) (reg m .r14) :=
    BytesAt.of_same hp14 fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [addr_add]
      exact hpush5 (24 + i) (by omega) (by omega)
  have hs7 : ∀ r, calleeSaved r = true → st7.data.regs.get64 r = m.regs.get64 r := by
    intro r hr
    have hmem := mem_saved_list r hr
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hm7.regs _ _ hrbx7]; exact KeccakF.load_of_wordAt hbx5
    rcases List.mem_cons.mp hmem with rfl | hu
    · rw [hm7.regs _ _ hr14_7]; exact KeccakF.load_of_wordAt h145
    rw [hm7.regs _ _ (hkr7 r hu)]
    show st5.data.regs.get64 r = _
    rw [hsv2.1 r (saved_list r (by simp [hu])), hm4.regs _ _ (hkr4 r hu)]
    show st3.data.regs.get64 r = _
    exact (e3 r (by simp [hu])).trans (eu2 r (by simp [hu]))
  -- The slots' bytes stay `0`, the tags' too.
  have F47 := Frame.ext F45 hk57 hso7 hW7own hW7got
  have hz7 : ∀ j < 16, ∀ i < 12, st7.data.dmem.get? (buf + BitVec.ofNat 64 (16 * j + i)) = some 0 :=
    fun j hj i hi ↦ by
      have hl : 16 * j + i < 256 := by omega
      have hs := sBuf.2 _ hl
      rw [F47.get_eq hs.2 ?_ id (by rw [hz4 j hj i hi]; rfl), hz4 j hj i hi]
      rintro (h | h)
      · refine (hh1.2.2 _ hl).2.2 ?_
        unfold scratch InRange at h
        unfold scratchRet InRange
        rw [ersp4] at h
        rw [ersp1]
        bv_omega
      · exact Apart.not_inRange (apart_symm aOutBuf) hh1.2.1 honw hl h
  have Fm4 := (F01.trans Fs4).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have aTagsOut : Apart tags (16 * 1) out 56 :=
    Solid.apart hh2 (by decide) (sOut.frame Fm4) (by decide)
  have htags7 : BytesAt st7.data.dmem tags (List.replicate 16 0) :=
    BytesAt.of_same (hzero hne2).2 fun i hi ↦ by
      simp only [List.length_replicate] at hi
      exact hso7 _ (Apart.not_inRange aTagsOut hh2.2.1 honw hi)
  -- The header.
  have hb1 : env3.regions[1]? = some (out, 56) := rfl
  have hw7 : ∀ o (v : Sym), o + 8 ≤ 56 → (∀ i < 8, findWrite 1 (o + i) fin.out.mem = some (v, i)) →
      WordAt st7.data.dmem (out + BitVec.ofNat 64 o) 8 (v.eval env3).toNat :=
    fun o v ho h ↦ wordAt_of_kword (hm7.bytesAt_write hb1 ho h)
  obtain ⟨w0, w8, w16, w24, w32, w40, w48⟩ := fin_w
  have ebx : (Sym.reg .rbx).eval env3 = buf := (hsv2.1 .rbx rfl).trans erbx4
  have e24 : ∀ o, out + 24#64 + BitVec.ofNat 64 o = out + BitVec.ofNat 64 (24 + o) := fun o ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hidx : IndexAt st7.data.dmem out ⟨buf, tags⟩ Index.new := by
    refine ⟨⟨?_, ?_, ?_, by simp [Index.new]⟩, ⟨?_, ?_, ?_, by simp [Index.new]⟩, ?_, fun i hi ↦ ?_, by decide, ?_⟩
    · have := hw7 0 (.lit 16) (by decide) w0
      rwa [BitVec.add_zero] at this
    · have := hw7 8 (.reg .rbx) (by decide) w8
      rwa [ebx] at this
    · exact hw7 16 (.lit 16) (by decide) w16
    · exact hw7 24 (.lit 16) (by decide) w24
    · have := hw7 32 (.reg .rax) (by decide) w32
      rwa [← e24 8] at this
    · have := hw7 40 (.lit 16) (by decide) w40
      rwa [← e24 16] at this
    · exact hw7 48 (.lit 0) (by decide) w48
    · simp only [Index.new, Array.size_replicate] at hi
      simp only [Index.new, Array.getElem_replicate]
      refine ⟨wordAt_zero fun i' hi' ↦ ?_, wordAt_zero fun i' hi' ↦ ?_⟩
      · rw [addr_add]; exact hz7 i hi i' (by omega)
      · rw [addr_add, addr_add]
        exact hz7 i hi (8 + i') (by omega)
    · simpa [Index.new] using htags7
  refine ⟨?_, ?_, hdf7.trans (hdf6.trans hdf5), σ2, ⟨buf, tags⟩, ?_, ?_, hidx, ?_,
    ⟨?_, (((hh01.trans hh12).trans hh24).trans hh45).trans hh57⟩⟩
  · rw [hpc7]
    exact load_ret (F := 32) (rest := [(out, 56)]) (StackOk.mono hst (by omega)) hret5
  · show st7.data.regs.get64 .rsp = _
    rw [hm7.regs _ _ hrsp7]
    exact frame_rsp (m := st5.data) (rest := [(out, 56)]) 32 8
  · refine rtPost_of_frame hs7 (Fm7.mono (fun _ h ↦ h) fun _ h ↦ h.elim) ?_ fun p _ ho hm ↦ Fm7.kept_at hm ho id
    have hS32 : S + 32 ≤ (rspOf m).toNat := hS
    rintro p ((hp | hp | (hp | hp | hp) | hp) | hp)
    · exact .inl (scratch_of_below hS32 le_rfl hp)
    · exact .inl (scratch_of_scratch hS32 ersp1 hp)
    · exact hp.elim
    · exact .inl (scratch_of_below hS32 (by decide) hp)
    · obtain ⟨he, hj⟩ := eq_add_of_inRange hp
      rcases (hh1.2.2 _ hj).1 with h | h | h
      · rw [← he] at h
        rcases F01.2.2.2.2.1 _ h with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact h.elim
      · rw [← he] at h; exact .inr (.inr (.inl (isNone_of_kept hk1 h)))
      · exact h.elim
    · exact .inl (scratch_of_scratch hS32 ersp4 hp)
    · exact .inr (.inr (.inr hp))
  · rintro p ⟨r, hr, hp⟩
    rw [List.mem_singleton] at hr
    subst hr
    exact (sOut5.at hp).2
  · exact liveSwap_two (by rw [hlive2, hlive1])
  · intro b hb
    simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact handed_lift hh1 F01 Ft7 (fun _ _ h ↦ h) hsr
    · exact handed_lift hh2 Fm4 F57 (fun _ _ h ↦ h) hsr

/-- **`Index::new` meets its contract** in the program's own run. -/
theorem index_new_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) {S : Nat} (hSb : rt.budget ≤ S) :
    Hints.IndexNewSpec rt S := fun σ m hpre ↦
  index_new_run hC hp hSb σ m ⟨hpre, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩ fun _ _ ↦ trivial

end

#guard_axioms ProverX64V3Clmul.Hints.IndexNewProof.index_new_run
#guard_axioms ProverX64V3Clmul.Hints.IndexNewProof.index_new_spec

end ProverX64V3Clmul.Hints.IndexNewProof

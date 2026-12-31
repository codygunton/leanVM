module

public import ProverAsm.Contract.Prove.BuildArgsAt
public import ProverAsm.Contract.Prove.HoldStarted
public import ProverAsm.Contract.Prove.ToExecution
import ProverAsm.Heavy

/-!
# The caller's frame at `prove_execution`'s call

`cpu::prove` calls `prove_execution` with the result, the program and the public input of its own caller, and with the
run
and the lanes' `Vec` in its own frame (`AtCall`). The code of `prove_execution` asks that these objects are apart from
each other, from the live blocks and from the stack (`LayoutPre`, `LateCaller`, `BuildCaller`).

`CallerPlaces` is what `cpu::prove`'s caller must give at its call, beside `CpuProvePreGot`: the three objects are
pairwise apart and off the GOT, and no live block has a byte of them or of the call's stack. From it and `AtCall`:

- `CallPair.layoutPre`: `LayoutPre`, with the run's sizes (`RunSizes`) as a premise;
- `CallPair.lateCaller`: `LateCaller`;
- `CallPair.buildCaller`: `BuildCaller`.

**`prove_to_execution_k`**: from Prove's entry to `prove_execution`'s with all of these, `TABLES` built and `TOPOLOGY`
detected.

`RunSizes` has the bounds on the program's length and on the run's. `runSizes_of` (`RunSizesOf.lean`) proves them from
what is known of the run.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove ProverAsm.Contract.Layout
open ProverX64V3Clmul.Shim (CpuProvePreGot CallerObjs EntryBase EntryHyp frameSize StartProgram)
open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites keysCell)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.CpuProve (AtCall base)
open ProverX64V3Clmul.Shim.ProveExec (LayoutPre hF)

@[expose] public section

/-- **What `cpu::prove`'s caller gives at the call** `m0`, with `S` bytes of stack and the runtime at `σ0`: the result
(RDI), the program (RSI) and the public input (R8) are pairwise apart, and no live block has a byte of the last two or
of the call's stack. -/
structure CallerPlaces [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  progRes : Apart (reg m0 .rsi) 216 (reg m0 .rdi) 296
  pubRes : Apart (reg m0 .r8) 48 (reg m0 .rdi) 296
  pubProg : Apart (reg m0 .r8) 48 (reg m0 .rsi) 216
  progGot : GotApart (reg m0 .rsi) 216
  pubGot : GotApart (reg m0 .r8) 48
  live : ∀ b ∈ σ0.live, ∀ q, InRange b.1 b.2 q →
    ¬ scratchRet m0 S q ∧ ¬ InRange (reg m0 .rsi) 216 q ∧ ¬ InRange (reg m0 .r8) 48 q

/-- **The bounds on the run's sizes** at `prove_execution`'s call: the program's length (`Bytecode::new` refuses more
than `2^30`), the memory's length and the rows of the six tables. -/
structure RunSizes (m : MachineData) : Prop where
  prog : (wordOf m.dmem (off (reg m .rsi) 16) 8).log2 ≤ 31
  mem : (wordOf m.dmem (off (reg m .rdx) 24) 8).log2 ≤ 32
  rows : ∀ t < 6, wordOf m.dmem (off (reg m .rdx) (80 + 32 * t)) 8 ≤ 2 ^ 30

end

public section

/-- A part of a range. -/
theorem in_part {a q : BitVec 64} {o n N : Nat} (h : InRange (off a o) n q) (hn : o + n ≤ N) : InRange a N q := by
  obtain ⟨i, hi, rfl⟩ := range_offset h
  rw [off, ProverAsm.Runtime.add_ofNat_add]
  exact inRange_offset (by omega)

theorem part_noWrap {a : BitVec 64} {o n N : Nat} (h : NoWrap a N) (hn : o + n ≤ N) (h0 : 0 < n) : NoWrap
    (off a o) n := by
  unfold NoWrap at h ⊢
  rw [off, show (a + BitVec.ofNat 64 o).toNat = a.toNat + o from Sym.toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {K : DataMem → Prop} {S Sc : Nat} {σ0 σ : RtState} {m0 mx : MachineData}
  {bl new : List HeapBlock} {q : BitVec 64}

/-- The state at `cpu::prove`'s call and at `prove_execution`'s, for the lemmas below: the runtime's precondition and
the
caller's objects at both, each live block of bytes that were the runtime's, unmapped or in a live block, and `AtCall`.
-/
structure CallPair (rt : Runtime) (K : DataMem → Prop) (S Sc : Nat) (σ0 σ : RtState) (m0 mx : MachineData)
    (bl new : List HeapBlock) : Prop where
  rt0 : RtPre rt S σ0 m0
  objs0 : CallerObjs σ0 m0 S [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)]
  rt1 : RtPre rt Sc σ mx
  objs1 : CallerObjs σ mx Sc [(reg mx .rdi, 296), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24),
    (reg mx .r8, 48)]
  src : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → SrcByte σ0 m0 q
  call : AtCall K m0 bl new mx
  size : Sc + 1024 ≤ S
  room : 2944 ≤ Sc

namespace CallPair

theorem baseNum (P : CallPair rt K S Sc σ0 σ m0 mx bl new) : (base m0).toNat = (rspOf m0).toNat - 1024 ∧
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := P.rt0
  have := P.size
  exact ⟨ProverX64V3Clmul.Shim.CpuProve.base_toNat (show 1024 ≤ _ by omega), h1, h2⟩

/-- A byte of the call's own stack, or of `cpu::prove`'s frame, is on the stack of `cpu::prove`'s call. -/
theorem frameByte (P : CallPair rt K S Sc σ0 σ m0 mx bl new) (h1 : (base m0).toNat - Sc ≤ q.toNat)
    (h2 : q.toNat < (base m0).toNat + 1032) : scratchRet m0 S q := by
  obtain ⟨hb, hS, ht⟩ := P.baseNum
  have := P.size
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold scratchRet
  rw [Sym.inRange_iff (by omega), hlo]
  omega

/-- The byte is data memory at `cpu::prove`'s call, not the runtime's, and in no block live there. -/
theorem not_live (P : CallPair rt K S Sc σ0 σ m0 mx bl new) (h1 : (m0.dmem.get? q).isSome) (h2 : ¬ σ0.own q)
    (h3 : ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun b hb hx ↦ by
  rcases P.src b hb q hx with h | h | ⟨b', hb', h⟩
  · exact h2 h
  · rw [Option.isNone_iff_eq_none.mp h] at h1
    cases h1
  · exact h3 b' hb' h

/-- An object of the caller's: its bytes are data memory and not the runtime's at `cpu::prove`'s call, off its stack. -/
theorem objByte (P : CallPair rt K S Sc σ0 σ m0 mx bl new) {o : BitVec 64 × Nat}
    (ho : o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)]) (hq : InRange o.1 o.2 q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m0 S q := by
  obtain ⟨h1, -, h3⟩ := P.objs0 o ho
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  exact ⟨h1 i hi, (h3 i hi).1, (h3 i hi).2⟩

/-- The run (RDX) and the lanes' `Vec` (RCX) are in `cpu::prove`'s frame. -/
theorem runByte (P : CallPair rt K S Sc σ0 σ m0 mx bl new)
    (hq : InRange (reg mx .rdx) 296 q ∨ InRange (reg mx .rcx) 24 q) : scratchRet m0 S q := by
  obtain ⟨hb, hS, ht⟩ := P.baseNum
  have hz := P.size
  rw [P.call.exec, P.call.lanes] at hq
  rcases hq with hq | hq
  · rw [Sym.inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)] at hq
    exact P.frameByte (by omega) (by omega)
  · rw [Sym.inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)] at hq
    exact P.frameByte (by omega) (by omega)

/-- A byte of the call's own stack, or of `cpu::prove`'s frame, is in no live block. -/
theorem frame_live (P : CallPair rt K S Sc σ0 σ m0 mx bl new) (C : CallerPlaces S σ0 m0)
    (h1 : (base m0).toNat - Sc ≤ q.toNat) (h2 : q.toNat < (base m0).toNat + 1032) :
    ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨hb, hS, ht⟩ := P.baseNum
  have := P.size
  have ho := ProverX64V3Clmul.Shim.CpuProve.stack_ok P.rt0 (a := q) (by omega) (by omega)
  exact P.not_live ho.1 ho.2 fun b hb' hx ↦ (C.live b hb' q hx).1 (P.frameByte h1 h2)

/-- **The call's stack is off the live blocks.** -/
theorem stack_live (P : CallPair rt K S Sc σ0 σ m0 mx bl new) (C : CallerPlaces S σ0 m0) :
    ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx Sc q := fun b hb' q hq hx ↦ by
  obtain ⟨hb, hS, ht⟩ := P.baseNum
  have := P.size
  have hlo : (rspOf mx - BitVec.ofNat 64 Sc).toNat = (base m0).toNat - Sc := by
    rw [P.call.rsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold scratchRet at hx
  rw [Sym.inRange_iff (by omega), hlo] at hx
  exact P.frame_live C (by omega) (by omega) b hb' hq

/-- **`LayoutPre` at `prove_execution`'s call.** `hal`: `cpu::prove`'s stack is 8 off a multiple of 16. -/
theorem layoutPre (P : CallPair rt K S Sc σ0 σ m0 mx bl new) (C : CallerPlaces S σ0 m0)
    (hal : (rspOf m0).toNat % 16 = 8)
    (hz : RunSizes mx) : LayoutPre Sc σ mx := by
  obtain ⟨hb, hS, ht⟩ := P.baseNum
  have hsz := P.size
  have hrm := P.room
  have hrs := P.call.rsp
  obtain ⟨p1, p2, p3⟩ := P.objs1 (reg mx .rsi, 216) (by simp)
  obtain ⟨-, r2, -⟩ := P.objs1 (reg mx .rdi, 296) (by simp)
  obtain ⟨-, e2, -⟩ := P.objs1 (reg mx .rdx, 296) (by simp)
  have hP : hF.P = 2936 := rfl
  have part : ∀ i < 8, off (off (reg mx .rsi) 16) i = reg mx .rsi + BitVec.ofNat 64 (16 + i) := fun i _ ↦ by
    rw [off, off, ProverAsm.Runtime.add_ofNat_add]
  have nw := part_noWrap (o := 16) (n := 8) p2 (by simp) (by simp)
  exact {
    align := by
      rw [hrs, hb]
      omega
    live := fun b hb' ↦ by
      obtain ⟨-, n1, -, -, n2, -⟩ := P.rt1.2.2.1.2.2 b hb'
      have hlo : (rspOf mx - BitVec.ofNat 64 (hF.P + 8)).toNat = (base m0).toNat - 2944 := by
        rw [hrs, hP, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      refine EntryImage.apart_of_disjoint n1 (by unfold NoWrap; rw [hlo, hP]; omega) n2 (by omega) fun q hq hx ↦ ?_
      rw [Sym.inRange_iff (by rw [hlo, hP]; omega), hlo, hP] at hx
      exact P.frame_live C (by omega) (by omega) b hb' hq
    map := fun i hi ↦ by rw [show off (reg mx .rsi) 16 + BitVec.ofNat 64 i = _ from part i hi]; exact p1 _ (by omega)
    noWrap := nw
    off_ := fun i hi ↦ by rw [part i hi]; exact p3 _ (by omega)
    got := fun l hl i hi hx ↦ C.progGot l hl i hi (by rw [← P.call.prog]; exact in_part hx (by simp))
    res := EntryImage.apart_of_disjoint nw r2 (by decide) (by decide) fun q hq hx ↦ by
      rw [P.call.prog] at hq
      rw [P.call.res] at hx
      exact Fragment.not_apart (P.objs0 (reg m0 .rsi, 216) (by simp)).2.1 (P.objs0 (reg m0 .rdi, 296) (by simp)).2.1
        (in_part hq (by simp)) hx C.progRes
    exec := EntryImage.apart_of_disjoint nw e2 (by decide) (by decide) fun q hq hx ↦ by
      rw [P.call.prog] at hq
      exact (P.objByte (o := (reg m0 .rsi, 216)) (by simp) (in_part hq (by simp))).2.2 (P.runByte (.inl hx))
    progLe := hz.prog
    memLe := hz.mem
    rowsLe := hz.rows }

/-- **`LateCaller` at `prove_execution`'s call.** -/
theorem lateCaller (P : CallPair rt K S Sc σ0 σ m0 mx bl new) (C : CallerPlaces S σ0 m0) : LateCaller σ mx := by
  obtain ⟨p1, -, -⟩ := P.objs1 (reg mx .rsi, 216) (by simp)
  obtain ⟨i1, -, -⟩ := P.objs1 (reg mx .r8, 48) (by simp)
  have np := (P.objs0 (reg m0 .rsi, 216) (by simp)).2.1
  have ni := (P.objs0 (reg m0 .r8, 48) (by simp)).2.1
  have nr := (P.objs0 (reg m0 .rdi, 296) (by simp)).2.1
  intro r hr
  simp only [lateObjs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨fun i hi ↦ ?_, fun l hl i hi hx ↦ C.progGot l hl i hi (by rw [← P.call.prog]; exact in_part hx (by simp)),
      fun q hq ↦ ?_⟩
    · show (mx.dmem.get? (off (reg mx .rsi) 184 + BitVec.ofNat 64 i)).isSome
      rw [off, ProverAsm.Runtime.add_ofNat_add]
      exact p1 _ (by dsimp only at hi; omega)
    · have h2 : InRange (reg mx .rsi) 216 q := in_part hq (by simp)
      have h3 := h2
      rw [P.call.prog] at h3
      have hb := P.objByte (o := (reg m0 .rsi, 216)) (by simp) h3
      refine ⟨P.not_live hb.1 hb.2.1 fun b hb hx ↦ (C.live b hb q hx).2.1 h3, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦
        hb.2.2 (P.runByte (.inl hx))⟩
      · -- two parts of the program
        have np' : NoWrap (reg mx .rsi) 216 := by rw [P.call.prog]; exact np
        unfold NoWrap at np'
        dsimp only at hq
        rw [off, Sym.inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _
          (by omega)] at hq hx
        omega
      · rw [P.call.res] at hx
        exact Fragment.not_apart np nr h3 hx C.progRes
  · refine ⟨i1, fun l hl i hi hx ↦ C.pubGot l hl i hi (by rw [← P.call.pub]; exact hx), fun q hq ↦ ?_⟩
    have h3 : InRange (reg m0 .r8) 48 q := by rw [← P.call.pub]; exact hq
    have hb := P.objByte (o := (reg m0 .r8, 48)) (by simp) h3
    refine ⟨P.not_live hb.1 hb.2.1 fun b hb hx ↦ (C.live b hb q hx).2.2 h3, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦
      hb.2.2 (P.runByte (.inl hx))⟩
    · rw [P.call.prog] at hx
      exact Fragment.not_apart ni np h3 (in_part hx (by simp)) C.pubProg
    · rw [P.call.res] at hx
      exact Fragment.not_apart ni nr h3 hx C.pubRes

/-- **`BuildCaller` at `prove_execution`'s call.** `hl`: the blocks are live; `hs`: the program's are off the stack of
`cpu::prove`'s call. -/
theorem buildCaller (P : CallPair rt K S Sc σ0 σ m0 mx bl new) (C : CallerPlaces S σ0 m0)
    (hl : ∀ b ∈ bl ++ new, b ∈ σ.live) (hs : ∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) :
    BuildCaller bl new mx := by
  have np := (P.objs1 (reg mx .rsi, 216) (by simp)).2.1
  have hoff : ∀ q, InRange (reg mx .rsi) 216 q → ¬ scratchRet m0 S q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun q hq ↦
    by
    rw [P.call.prog] at hq
    have hb := P.objByte (o := (reg m0 .rsi, 216)) (by simp) hq
    exact ⟨hb.2.2, P.not_live hb.1 hb.2.1 fun b hb hx ↦ (C.live b hb q hx).2.1 hq⟩
  exact {
    got := by rw [P.call.prog]; exact C.progGot
    exec := EntryImage.apart_of_disjoint np (P.objs1 (reg mx .rdx, 296) (by simp)).2.1 (by decide)
      (by decide) fun q hq hx ↦
      (hoff q hq).1 (P.runByte (.inl hx))
    lanes := EntryImage.apart_of_disjoint np (P.objs1 (reg mx .rcx, 24) (by simp)).2.1 (by decide)
      (by decide) fun q hq hx ↦
      (hoff q hq).1 (P.runByte (.inr hx))
    blocks := fun b hb q hx hq ↦ (hoff q hq).2 b (hl b hb) hx
    code := fun b hb q hx ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact ⟨fun h ↦ hs b hb i hi (P.runByte (.inl h)), fun h ↦ hs b hb i hi (P.runByte (.inr h))⟩
    new := P.call.fresh }

end CallPair

end

/-! ## From the ends of the walk -/

section
variable [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop}
  {σ0 σ σs : RtState} {m0 mx ms : MachineData} {H : BitVec 64 → Prop} {S Sc : Nat} {tb cell : BitVec 64} {off n : Nat}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ : Nat} {K : DataMem → Prop}

/-- **The two calls**, from `cpu::prove`'s precondition and `prove_execution`'s entry in its walk (`AtExecution`). -/
theorem SharedEntry.pair [CallShape] (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 Sc σ H x program bl e ks ebl kbl ρ mx)
    (hpre : CpuProvePreGot ProverAsm.Model.End.Repr.callRepr rt S σ0 x program bl ρ m0)
    (hc : AtCall K m0 bl (ebl ++ kbl) mx) (hS : Sc + 1024 ≤ S) (hr : 2944 ≤ Sc) :
    CallPair rt K S Sc σ0 σ m0 mx bl (ebl ++ kbl) where
  rt0 := hpre.1
  objs0 := hpre.2.2.2.2.2.2.2.2.2.2.1
  rt1 := h.1.1.1
  objs1 := h.1.1.2.2.2.2.2.2.2.2.2.2.2
  src b hb q hq := h.2.2.2.1.1.live b hb q hq
  call := hc
  size := hS
  room := hr

/-- **What `prove_execution`'s code asks of its caller**, at its call in `cpu::prove`'s walk: `LayoutPre`, `LateCaller`,
`BuildCaller`, and its stack off the live blocks. `C`: what `cpu::prove`'s caller gives; `hz`: the run's sizes. -/
theorem SharedEntry.caller [CallShape] (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 Sc σ H x program bl e ks ebl kbl ρ mx)
    (hpre : CpuProvePreGot ProverAsm.Model.End.Repr.callRepr rt S σ0 x program bl ρ m0)
    (hc : AtCall K m0 bl (ebl ++ kbl) mx) (hS : Sc + 1024 ≤ S) (hr : 2944 ≤ Sc) (C : CallerPlaces S σ0 m0)
    (hz : RunSizes mx) : LayoutPre Sc σ mx ∧ LateCaller σ mx ∧ BuildCaller bl (ebl ++ kbl) mx ∧
      ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx Sc q := by
  have P := h.pair hpre hc hS hr
  refine ⟨P.layoutPre C hpre.align hz, P.lateCaller C, P.buildCaller C (fun b hb ↦ ?_) hpre.2.2.2.2.1, P.stack_live C⟩
  exact h.1.1.2.2.2.2.2.1 b (by rw [List.append_assoc]; exact hb)

end

/-! ## From Prove's entry -/

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop}
  {σ : RtState} {m : MachineData}

/-- **`leanvm_prover_prove` gives `CallerPlaces`** at its call of `cpu::prove`: the three objects are in its frame
(`AtSlots`), and its stack is off the live blocks (`OffFrame`). -/
theorem callerPlaces_of (he : EntryBase b x R) (hs : AtSlots b m) (hl : OffFrame b σ.live) :
    CallerPlaces b.S σ m := by
  have hfs : frameSize = 912 := rfl
  have h1 := he.rsp
  have h2 := ProverX64V3Clmul.Shim.stack_toNat he
  have h3 := ProverX64V3Clmul.Shim.Ctx.base_toNat he
  have num : ∀ o, o ≤ 912 → (b.base + BitVec.ofNat 64 o).toNat = b.base.toNat + o := fun o ho ↦
    Sym.toNat_add_ofNat _ _ (by omega)
  have n1 := num 48 (by decide)
  have n2 := num 424 (by decide)
  have n3 := num 376 (by decide)
  have got : ∀ o n, o + n ≤ frameSize + 8 → GotApart (b.base + BitVec.ofNat 64 o) n := fun o n hn l hl i hi hx ↦
    he.gotApart _ ProverX64V3Clmul.Shim.objs_stack l hl i hi (ProverX64V3Clmul.Shim.stack_of_frame he hn hx)
  have hsc : ∀ q, scratchRet m b.S q → InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hs.rsp] at hq
    exact Nat.lt_of_lt_of_le hq (by omega)
  exact {
    progRes := by rw [hs.prog, hs.res]; unfold Apart; omega
    pubRes := by rw [hs.pub, hs.res]; unfold Apart; omega
    pubProg := by rw [hs.pub, hs.prog]; unfold Apart; omega
    progGot := by rw [hs.prog]; exact got 424 216 (by decide)
    pubGot := by rw [hs.pub]; exact got 376 48 (by decide)
    live := fun c hc q hq ↦ ⟨fun h ↦ hl c hc q hq (hsc q h), fun h ↦ hl c hc q hq (by
      rw [hs.prog] at h
      exact ProverX64V3Clmul.Shim.stack_of_frame he (by decide) h), fun h ↦ hl c hc q hq (by
      rw [hs.pub] at h
      exact ProverX64V3Clmul.Shim.stack_of_frame he (by decide) h)⟩ }

/-- **`TOPOLOGY` at `prove_execution`'s entry** is detected with a number of threads below `2 ^ 64`. -/
theorem SharedEntry.topology [CallShape] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop}
    {σ0 σs : RtState} {m0 mx ms : MachineData} {H : BitVec 64 → Prop} {S : Nat} {tb cell : BitVec 64} {off : Nat}
    {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    {ρ : Nat} (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx)
    (ht : ∃ T, TopologyAt T mx.dmem) : ∃ n < 2 ^ 64, TopologyAt n mx.dmem := by
  have h1 : (readyVocab tb cell off σs ms).Sh.At σ mx.dmem H := h.2.1.1
  obtain ⟨H₁, H₂, ⟨⟨M, hr, -⟩, -⟩, -⟩ := h1
  obtain ⟨T, ht⟩ := ht
  refine hr.topology.resolve_left fun hc ↦ ?_
  obtain ⟨_, _, -, -, h0, -⟩ := ht
  exact absurd (hc.2.symm.trans h0.2) (by decide)

/-- **From Prove's entry through `start` to `prove_execution`'s entry**, cold or warm, with `start`'s contract that
names its statics. The run ends in one of these:

- `prove_execution`'s entry (`AtExecution`) with `TABLES` built, in a call of `cpu::prove` from `m` with `SharedCall`
and `CallerPlaces`;
- `cpu::prove`'s return from that call (`execute_with` gave an error);
- `FinalK`: Prove returned an error of the input, or an allocation failed;
- `Stp`, where `execute_once`'s contract may end.

`he` to `hstk` are `prove_to_cpu_prove_k`'s premises. `hone` is `execute_once`'s contract in each such call. -/
theorem prove_to_execution_kIn {Stp : MachineState → Prop} {Trace Block : Type} {C : Callees (EntryTypes Trace Block)}
    {XR : ExecRepr Trace Block} {Rel : OnceRel Trace Block} {tb cell : BitVec 64} {off k k' So Sc : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hp' : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    (hstart : StartSpecK ProverAsm.Model.End.Repr.shimRepr b.rt b.S
      (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hfree : FreeSpec b.rt b.S)
    (hdrop : ProverX64V3Clmul.Shim.ProgramDropSpec ProverAsm.Model.End.Repr.shimRepr b.rt b.S)
    (hrun : ∀ program, OnceRuns C Rel x program)
    (hone : ∀ σ program bl m, SharedCall ProverAsm.Model.End.Repr.shimRepr tb cell off b.σ₀ b.m0
        (sharedMem tb (withTables M m.dmem) t) b.S σ program bl m →
      ExecuteOnceSharedIn Stp (readyVocab tb cell off b.σ₀ b.m0) ProverAsm.Model.End.Repr.shimRepr Rel XR b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) σ m)
    (hmc : MemcpySpec b.rt Sc) (hfree' : FreeSpec b.rt Sc) (hSo : So + 672 ≤ Sc)
    (hS : Sc + 1024 ≤ b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ σ program bl m, StartProgram x program ∧
        CpuProvePreGot ProverAsm.Model.End.Repr.shimRepr b.rt b.S σ x program bl x.rho m ∧
        SharedCall ProverAsm.Model.End.Repr.shimRepr tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M m.dmem) t) b.S σ
          program bl m ∧ CallerPlaces b.S σ m ∧
        ((AtExecution C XR b.rt tb cell off b.σ₀ b.m0 (sharedMem tb
          (withTables M m.dmem) t) σ m b.S Sc x program bl x.rho
            st ∧ TablesBuilt st.data.dmem) ∨
          st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' H',
            CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨
              HeldMem σ (sharedMem tb (withTables M m.dmem) t) p)
              (fun p ↦ False ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) m st.data ∧ st.data.df = false ∧
            (readyVocab tb cell off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')) ∨ FinalK C b tb x st ∨ Stp st)
      ⟨b.m0, Host.addrOf b.k⟩ := by
  refine (prove_to_cpu_prove_k (C := C) he himg hh hr hs hm hcw hR hcall hp hstart hpath hkeys hRm hstk hfree
    hdrop).bind fun st h ↦ ?_
  rcases h with ⟨hpc, σ, program, bl, h1, h2, h3, h4, h5, h6, -⟩ | h
  · have hC := callerPlaces_of he.toEntryBase h6 h5
    rw [show st = ⟨st.data, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ from by rw [← hpc]]
    refine (cpu_prove_to_execution_built (C := C) (XR := XR) hp' hpw h2 h3 hrun (hone σ program bl st.data h3) h4.2 hmc
      hfree' hSo hS).mono fun st' h ↦ ?_
    rcases h with h | ⟨a, c, σ', H', h4, h5, -, h6, -⟩ | h
    · exact .inl ⟨σ, program, bl, st.data, h1, h2, h3, hC, .inl h⟩
    · exact .inl ⟨σ, program, bl, st.data, h1, h2, h3, hC, .inr ⟨a, c, σ', H', h4, h5, h6⟩⟩
    · exact .inr (.inr h)
  · exact .done _ (.inr (.inl h))

/-- **`prove_to_execution_kIn`** where the only stop of `execute_once` is the failure of an allocation. The run ends in
one of these:

- `prove_execution`'s entry (`AtExecution`) with `TABLES` built, in a call of `cpu::prove` from `m` with `SharedCall`
and `CallerPlaces`;
- `cpu::prove`'s return from that call (`execute_with` gave an error);
- `FinalK`: Prove returned an error of the input, or an allocation failed.

`he` to `hstk` are `prove_to_cpu_prove_k`'s premises. `hone` is `execute_once`'s contract in each such call. -/
theorem prove_to_execution_k {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {Rel : OnceRel Trace Block} {tb cell : BitVec 64} {off k k' So Sc : Nat} {M : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hp' : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    (hstart : StartSpecK ProverAsm.Model.End.Repr.shimRepr b.rt b.S
      (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hfree : FreeSpec b.rt b.S)
    (hdrop : ProverX64V3Clmul.Shim.ProgramDropSpec ProverAsm.Model.End.Repr.shimRepr b.rt b.S)
    (hrun : ∀ program, OnceRuns C Rel x program)
    (hone : ∀ σ program bl m, SharedCall ProverAsm.Model.End.Repr.shimRepr tb cell off b.σ₀ b.m0
        (sharedMem tb (withTables M m.dmem) t) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) ProverAsm.Model.End.Repr.shimRepr Rel XR b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) σ m)
    (hmc : MemcpySpec b.rt Sc) (hfree' : FreeSpec b.rt Sc) (hSo : So + 672 ≤ Sc)
    (hS : Sc + 1024 ≤ b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ σ program bl m, StartProgram x program ∧
        CpuProvePreGot ProverAsm.Model.End.Repr.shimRepr b.rt b.S σ x program bl x.rho m ∧
        SharedCall ProverAsm.Model.End.Repr.shimRepr tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M m.dmem) t) b.S σ
          program bl m ∧ CallerPlaces b.S σ m ∧
        ((AtExecution C XR b.rt tb cell off b.σ₀ b.m0 (sharedMem tb
          (withTables M m.dmem) t) σ m b.S Sc x program bl x.rho
            st ∧ TablesBuilt st.data.dmem) ∨
          st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' H',
            CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨
              HeldMem σ (sharedMem tb (withTables M m.dmem) t) p)
              (fun p ↦ False ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) m st.data ∧ st.data.df = false ∧
            (readyVocab tb cell off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')) ∨ FinalK C b tb x st)
      ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_execution_kIn he himg hh hr hs hm hcw hR hcall hp hp' hpw hstart hpath hkeys hRm hstk hfree hdrop hrun
    (fun σ program bl m h ↦ executeOnceSharedIn_alloc.mpr (hone σ program bl m h)) hmc hfree' hSo hS).mono fun _ h ↦
      h.imp_right fun h ↦ h.elim id .inr

end

end

#guard_axioms SharedEntry.pair
#guard_axioms SharedEntry.caller
#guard_axioms SharedEntry.topology
#guard_axioms prove_to_execution_kIn
#guard_axioms prove_to_execution_k

end ProverAsm.Contract.Prove.EntryImage

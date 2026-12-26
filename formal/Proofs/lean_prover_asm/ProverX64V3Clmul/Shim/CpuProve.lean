module

public import ProverX64V3Clmul.Shim.CpuProveCuts
public import ProverX64V3Clmul.Shim.Contracts
public import ProverAsm.Contract.Prove.DispatchFrame
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Runtime.X64.FinishGrow
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `cpu::prove`'s frame, ranges, words and model

What the walk of `cpu::prove` (`Shim/CpuForm`) needs that names no thread pool:

- `base`, `objs`, `frameRs`: the frame's base, the function's objects, the regions of every cut (`mk_regions`,
  `entry_regions`); `W0`: the bytes that the function writes itself (`inLim_w0`);
- the frame on the call's stack (`scratchRet_frame`, `scratchRet_callee`), apart from what is off it (`apart_frame`);
- words that a walk wrote or that a cut knows, as numbers (`wordOf_at`, `wordOf_known`); a copy in a walk (`leaf_copy`);
- the model's bytes at a bad rate, on an error and on a run (`proveBytes_rate`, `proveBytes_err`, `proveBytes_ok`);
- the tests of the rate and of the result's niche (`rate_spec`, `niche_spec`).
-/

namespace ProverX64V3Clmul.Shim.CpuProve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub)

set_option Elab.async false

set_option linter.unusedSectionVars false

@[expose] public section

variable {Trace Block : Type}

/-! ## The function's memory -/

/-- The frame's base, the callees' RSP at their entry. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 frameSize

/-- The function's objects: the result, the program, the public input. -/
abbrev objs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)]

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The regions of every cut: the frame, the result, the GOT slots of `memcpy` and `free`. -/
def frameRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0, frameSize + 8), (reg m0 .rdi, 296), (gotAddr "memcpy", 8), (gotAddr "free", 8)]

/-! ## Ranges -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- The function's writable bytes: the frame below the return address, the result. -/
def W0 (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (base m0) frameSize a ∨ InRange (reg m0 .rdi) 296 a

/-- The frame's base, in numbers. -/
theorem base_toNat (hS0 : frameSize ≤ (rspOf m0).toNat) :
    (base m0).toNat = (rspOf m0).toNat - frameSize := rsp_sub hS0

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : RtPre rt S σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte of the outer stack is on the call's stack. -/
theorem scratchRet_of_out (hS : frameSize ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a) : scratchRet m0 S a := by
  unfold scratchRet
  unfold InRange at h ⊢
  omega

/-- A frame byte is on the call's stack. -/
theorem scratchRet_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A byte of a range of the frame is on the call's stack. -/
theorem scratchRet_of_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {o n : Nat}
    (hon : o + n ≤ frameSize + 8) {p : BitVec 64} (h : InRange (base m0 + BitVec.ofNat 64 o) n p) :
    scratchRet m0 S p := by
  have hn : 0 < n := by unfold InRange at h; omega
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hfs : frameSize = 1024 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := p) (n := frameSize + 8) (by omega)
    (by omega)
  exact scratchRet_frame hpre hS hi

/-- A range off the call's stack is apart from the frame. -/
theorem apart_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (base m0) (frameSize + 8) b n := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  by_contra h
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  apply hoff j hj
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A range apart from the GOT slots is apart from slot `l`. -/
theorem apart_got {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n) (hg : GotApart a n) {l : Label}
    (hl : l ∈ runtimeSyms) (hnwg : NoWrap (gotAddr l) 8) : Apart a n (gotAddr l) 8 := by
  unfold Apart
  unfold NoWrap at hnw hnwg
  by_contra h
  by_cases hle : a.toNat ≤ (gotAddr l).toNat
  · apply hg l hl 0 (by decide)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply hg l hl (a.toNat - (gotAddr l).toNat) (by omega)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

omit [Kraken.Labels] in
theorem memcpy_mem : "memcpy" ∈ runtimeSyms := by decide

omit [Kraken.Labels] in
theorem free_mem : "free" ∈ runtimeSyms := by decide

end

/-! ## The cuts' regions and the function's bytes -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
  {ρ : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 frameSize (gotLabs ["memcpy", "free"])

theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, frameSize + 8), (g0 m0 5, 296), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h18 : g0 m0 18 = gotAddr "memcpy" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 frameSize 17, frameSize + 8), (fixedG m0 frameSize Reg64.rdi.idx, 296), _, _] = _
  rw [fixedG_reg]
  rfl

/-- **The regions of a cut past the entry** are `frameRs`. -/
theorem mk_regions {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {dirty : List (Nat × Nat × Nat)} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 frameSize O H (mk i regs words dirty ret) P g st rel) :
    (mk i regs words dirty ret).regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "memcpy") 2 rfl
  have h19 := hA.m.labels (gotLabel "free") 3 rfl
  have hb2 : ((mk i regs words dirty ret).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (mk i regs words dirty ret).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((mk i regs words dirty ret).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (mk i regs words dirty ret).envAt k g st.data) (b := g 19) (n := 8) rfl
  rw [hb2] at h18
  rw [hb3] at h19
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show [(g 17, frameSize + 8), (g 5, 296), (g 18, 8), (g 19, 8)] = _
  rw [h17, h18, h19, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- The ranges a walk may write: the frame below the return address, the result. -/
def okq (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296))

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0 {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a)
    (hnw : NoWrap (base m0) (frameSize + 8)) (hnwr : NoWrap (reg m0 .rdi) 296) : W0 m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  unfold NoWrap at hnw hnwr
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega

/-- A callee's stack is the function's call stack. -/
theorem scratchRet_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  rw [inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte of the function's call stack was neither the runtime's nor unmapped. -/
theorem stack_not_fr (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    ¬(σ0.own a ∨ Unm m0 a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  unfold scratchRet at h
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  obtain ⟨hm, ho⟩ := stack_ok hrt (a := a) (by omega) (by omega)
  rintro (h | h)
  · exact ho h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

end

/-! ## Words, the model, the runtime's blocks -/

section
variable [Kraken.Labels]

/-- A mapped word is the number its bytes spell. -/
theorem word_toNat {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    (word d a).toNat = wordOf d a 8 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    ← LibcWitness.wordOf_eq_ofBytes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]

/-- The number in 8 bytes holding a value's bytes is the value. -/
theorem wordOf_of_bytes {d : DataMem} {a v : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i)) : wordOf d a 8 = v.toNat :=
  (LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi).2

/-- **A word a leaf wrote**, as a number. -/
theorem wordOf_at {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    wordOf m.dmem (b + BitVec.ofNat 64 off) 8 = (v.eval env).toNat :=
  wordOf_of_bytes fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
    unfold memByte
    rw [hw t ht]

/-- **A word the cut knows**, as a number. -/
theorem wordOf_known {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {w : Write} (hw : w ∈ S.known) (hn : w.n = 8) :
    wordOf env.mem0 (env.base w.r + BitVec.ofNat 64 w.off) 8 = (w.v.eval env).toNat :=
  wordOf_of_bytes fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm.known w hw t (by omega)

end

section
variable {C : Callees (EntryTypes Trace Block)} {prog : LeanIsaProgram} {input : PublicInput}
  {program : ProverAsm.Model.Shim.Program} {hints : (EntryTypes Trace Block).Hints} {ρ : Nat}

/-- `cpu::prove`'s bytes at a rate outside `1..=4`. -/
theorem proveBytes_rate (h : ¬(1 ≤ ρ ∧ ρ ≤ 4)) :
    proveBytes C prog input program hints ρ = .error (.invalidRate ρ) := by
  unfold proveBytes ProverAsm.Model.Orch.prove
  simp only [h, not_false_eq_true, ↓reduceIte]

/-- `cpu::prove`'s bytes on a run's error. -/
theorem proveBytes_err (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {e : (EntryTypes Trace Block).ExecError}
    (he : (C.executeWith program hints (input.word0, input.word1)).1 = .error e) :
    proveBytes C prog input program hints ρ = .error (.execution e) := by
  unfold proveBytes ProverAsm.Model.Orch.prove
  simp only [hρ, and_self, not_true_eq_false, ↓reduceIte]
  change (C.4 program hints (input.word0, input.word1)).1 = _ at he
  simp only [he]

/-- `cpu::prove`'s bytes on a run: `prove_execution`'s. -/
theorem proveBytes_ok (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {e : Execution (EntryTypes Trace Block)}
    (he : (C.executeWith program hints (input.word0, input.word1)).1 = .ok e) :
    proveBytes C prog input program hints ρ =
      proveExecBytes C prog input program e (C.executeWith program hints
        (input.word0, input.word1)).2 ρ := by
  unfold proveBytes ProverAsm.Model.Orch.prove proveExecBytes
  simp only [hρ, and_self, not_true_eq_false, ↓reduceIte]
  change (C.4 program hints (input.word0, input.word1)).1 = _ at he
  simp only [he]
  cases proveExecution C program e (C.executeWith program hints (input.word0, input.word1)).2
    (input.word0, input.word1) ρ with
  | error => simp only
  | ok r =>
    obtain ⟨S, _⟩ := r
    simp only
    cases transcriptBytes prog input S <;> rfl

end

/-- `x - 1 < 4`, as `x + (2^64 - 1)`, without `2^64`-sized arithmetic. -/
theorem dec_lt4 (x : BitVec 64) :
    (x + BitVec.ofNat 64 18446744073709551615).toNat < 4 ↔ 1 ≤ x.toNat ∧ x.toNat ≤ 4 := by
  by_cases h0 : x = 0#64
  · subst h0
    decide
  · have hx0 : x.toNat ≠ 0 := fun h ↦ h0 (BitVec.eq_of_toNat_eq (by simp [h]))
    have h1 : 1#64 ≤ x := by
      rw [BitVec.le_def, BitVec.toNat_ofNat]
      omega
    rw [show BitVec.ofNat 64 18446744073709551615 = -1#64 by decide, ← BitVec.sub_eq_add_neg,
      BitVec.toNat_sub_of_le h1, BitVec.toNat_ofNat]
    omega

/-- The rate's test: `rate - 1 < 4`. -/
theorem rate_spec [Kraken.Labels] {env : Env} :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.var 9) (.lit 18446744073709551615)) (.lit 4)).eval env =
      decide (1 ≤ (env.vars 9).toNat ∧ (env.vars 9).toNat ≤ 4) := by
  -- rewrites, not a defeq check: the kernel's unfolding of the literals recurses too deep
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult,
    BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (dec_lt4 _)

/-! ## The entry -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- The frame's region in an environment whose regions are `frameRs`. -/
theorem region0 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl

/-- The result's region. -/
theorem region1 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[1]? = some (reg m0 .rdi, 296) := by rw [he]; rfl

/-- The frame's base in such an environment. -/
theorem base0 {env : Env} (he : env.regions = frameRs m0) : env.base 0 = base m0 :=
  Env.base_eq (region0 he)

/-- The ghosts at the entry: the rate's and the arguments'. -/
theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  unfold g0
  rw [entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 frameSize r

end

/-! ## Bytes across the walks -/

/-- The newest write covering a byte is one of the writes. -/
theorem findWrite_some {r i : Nat} {ws : List Write} {v : Sym} {t : Nat}
    (h : findWrite r i ws = some (v, t)) :
    ∃ w ∈ ws, w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n ∧ w.v = v ∧ t = i - w.off := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    unfold findWrite at h
    split at h
    · rename_i hw
      cases h
      exact ⟨w, List.mem_cons_self .., hw.1, hw.2.1, hw.2.2, rfl, rfl⟩
    · obtain ⟨w', hw', h'⟩ := ih h
      exact ⟨w', List.mem_cons_of_mem _ hw', h'⟩

/-- **A copy in a walk**: the leaf `S` wrote bytes `[dst, dst + n)` of region `rd` with the
words the cut knows at bytes `[src, src + n)` of region `rs`, which it did not write. -/
def copyOk (S : SState) (rd dst rs src n : Nat) : Bool :=
  (List.range n).all fun t ↦ findWrite rs (src + t) S.mem == none &&
    match findWrite rs (src + t) S.known with
    | some p => findWrite rd (dst + t) S.mem == some p
    | none => false

/-- A copy's bytes: the leaf's destination holds the cut's source, which the leaf kept. -/
theorem leaf_copy [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {rd dst rs src n : Nat} {bd bs : BitVec 64} {nd ns : Nat}
    (hd : env.regions[rd]? = some (bd, nd)) (hs : env.regions[rs]? = some (bs, ns))
    (hdn : dst + n ≤ nd) (hsn : src + n ≤ ns) (h : copyOk S rd dst rs src n = true) {t : Nat}
    (ht : t < n) :
    m.dmem.get? (bd + BitVec.ofNat 64 (dst + t)) = env.mem0.get? (bs + BitVec.ofNat 64 (src + t)) ∧
      m.dmem.get? (bs + BitVec.ofNat 64 (src + t)) =
        env.mem0.get? (bs + BitVec.ofNat 64 (src + t)) := by
  have hc := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hnone, hk⟩ := hc
  have hsm := hm.mem rs bs ns hs (src + t) (by omega)
  unfold memByte at hsm
  rw [hnone] at hsm
  refine ⟨?_, hsm⟩
  rw [hm.mem rd bd nd hd (dst + t) (by omega)]
  unfold memByte
  split at hk
  · rename_i p hp
    rw [beq_iff_eq] at hk
    rw [hk]
    obtain ⟨v, i⟩ := p
    obtain ⟨w, hw, hwr, hlo, hhi, rfl, rfl⟩ := findWrite_some hp
    have := hm.known w hw (src + t - w.off) (by omega)
    rw [hwr, Env.base_eq hs, show w.off + (src + t - w.off) = src + t by omega] at this
    exact this.symm
  · cases hk

/-- A word read through a moved range. -/
theorem wordOf_move {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Runtime.wordOf d' a' n = ProverAsm.Runtime.wordOf d a n := by
  unfold ProverAsm.Runtime.wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

/-- A field read through a moved range. -/
theorem fieldOf_move {d d' : DataMem} {a a' : BitVec 64} {N j : Nat}
    (h : ∀ i < N, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hj : 8 * j + 8 ≤ N) : fieldOf d' a' j = fieldOf d a j := by
  unfold fieldOf
  exact wordOf_move fun i hi ↦ by rw [addr_add, addr_add]; exact h _ (by omega)

/-- The first field. -/
theorem fieldOf_zero (d : DataMem) (a : BitVec 64) : fieldOf d a 0 = wordOf d a 8 := by
  unfold fieldOf
  simp

/-- `Execution`'s error does not read memory past its fields. -/
theorem resultAt_exec {T : Types} {pcOf : T.ExecError → Nat}
    {faultOf : T.ExecError → ProverAsm.Model.Execute.Fault} {f : Nat → Nat} {d d' : DataMem}
    {e : T.ExecError} {bl : List HeapBlock}
    (h : ResultAt pcOf faultOf f d (.error (.execution e)) bl) :
    ResultAt pcOf faultOf f d' (.error (.execution e)) bl := by
  simpa only [ResultAt] using h

/-! ## Facts across the cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- A result byte is in a walk's range over region `1`. -/
theorem inLim_res {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (1, 0, 296) ∈ L) (hnw : NoWrap (reg m0 .rdi) 296) {a : BitVec 64}
    (h : InRange (reg m0 .rdi) 296 a) : InLim env L a := by
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .rdi, 296, region1 he, by simp only; omega, by simp only; omega⟩

end

/-- The niche test of `execute_with`'s result. -/
theorem niche_spec [Kraken.Labels] {env : Env} :
    (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval env =
      decide ((env.vars 30).toNat = 2 ^ 64 - 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : (env.vars 30).toNat = 2 ^ 64 - 1
  · have he : env.vars 30 = 18446744073709551615#64 := BitVec.eq_of_toNat_eq (by simp [h])
    simp [he]
  · have he : env.vars 30 ≠ 18446744073709551615#64 := fun he ↦ h (by rw [he]; rfl)
    rw [beq_eq_false_iff_ne.mpr he, decide_eq_false h]

/-! ## `memcpy` and the niche test -/

/-- `memcpy`'s copy's words: ghosts `30` to `66` at `672(%rsp)`. -/
def copyRes : List (Nat × Nat × Nat) := (List.range 37).map fun j ↦ (0, 680 + 8 * j, 30 + j)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- A word of a cut past the entry that the leaf `S'` holds as `v` in region `0` at `off`, as a
field of the frame. -/
theorem frame_word {env : Env} (he : env.regions = frameRs m0) {S' : SState} {d : MachineData}
    (hm : Match env S' d) {off : Nat} {v : Sym} (hoff : off + 8 ≤ frameSize + 8)
    (hw : ∀ t < 8, findWrite 0 (off + t) S'.mem = some (v, t)) :
    wordOf d.dmem (base m0 + BitVec.ofNat 64 off) 8 = (v.eval env).toNat :=
  wordOf_at hm (region0 he) hoff hw

/-- `Execution`'s error copied to the result: the result's word `j < 13` is the copy's `j + 1`. -/
theorem err_fields {env : Env} (he : env.regions = frameRs m0) {S' : SState} {d : MachineData}
    (hm : Match env S' d)
    (hw : ∀ j < 13, ∀ t < 8, findWrite 1 (8 * j + t) S'.mem = some (.var (31 + j), t))
    (hk : ∀ j < 13, ⟨0, 680 + 8 * (j + 1), 8, .var (31 + j)⟩ ∈ S'.known) {j : Nat} (hj : j < 13) :
    fieldOf d.dmem (reg m0 .rdi) j = fieldOf env.mem0 (base m0 + BitVec.ofNat 64 680) (j + 1) := by
  unfold fieldOf
  rw [wordOf_at hm (region1 he) (off := 8 * j) (v := .var (31 + j)) (by omega) (hw j hj), addr_add,
    ← base0 he]
  exact (wordOf_known hm (hk j hj) rfl).symm

end

end

end ProverX64V3Clmul.Shim.CpuProve

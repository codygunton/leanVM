module

public import ProverX64V3Clmul.Runtime.Threads.Start.Hooks
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
import all ProverX64V3Clmul.Runtime.Threads.Start.Hooks

/-!
# The segments of the worker closure's `call_once` shim (threads, a thread's start)

The shim's two walks of `Start/Hooks.lean` as runs: its frame is the 176 bytes at `fb` (the 168 below the return
address and the return address), `fb` 16-byte aligned.

- `shHead_run` (0 → the spawn hooks' call at 23): it reads the closure's 56 bytes at `dp` (read only) and writes only
  the frame, where it copies them to `fb + 64` (the copy's seven words, the leaf's writes); RDI the copy, RBX `dp`,
  RAX the closure's word at 48;
- `shLoop_run` (24 → the pool loop's call at 26): on the frame alone; RDI and RSI the copy's words at 96 and 104
  (the frame's words at `fb + 96` and `fb + 104`).
-/

namespace ProverAsm.Threads.Start.Hooks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

@[expose] public section

/-- **A thread at the shim's entry** (placed at `k`): RSP the return address's slot, `fb + 168`; RDI the closure's
data `dp`; the frame mapped. -/
structure ShEntry [Host] (k : Nat) (fb dp : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 0)
  rsp : rspOf st.data = fb + 168#64
  rdi : reg st.data .rdi = dp
  mapped : Mapped st.data.dmem fb 176

/-- **A thread in the shim at its place `j`**, after the prologue: RSP `fb`, the frame mapped. -/
structure ShAt [Host] (k : Nat) (fb : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = fb
  mapped : Mapped st.data.dmem fb 176

/-- The shim's entry environment: region 0 the frame, region 1 the closure's 56 bytes, read only. -/
abbrev envSh (fb dp : BitVec 64) (u : MachineData) : Env :=
  { Env.ofMachine u [(fb, 176), (dp, 56)] (fun _ ↦ 0) 0 with roRegions := [1] }

end

public section

section
variable [Host] {k : Nat} {fb dp : BitVec 64}

/-- The frame's base is 16-byte aligned (`alignFact 0 16`) in any environment with region 0 at `fb`. -/
theorem shAlign_ok {E : Env} (h0 : E.base 0 = fb) (hal : fb.toNat % 16 = 0) :
    ((alignFact 0 16).1.eval E).toNat < (alignFact 0 16).2 := by
  show (BinOp.apply .and .W64 (E.base 0 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [h0, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (15 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

variable (hp : Placed Closure0Closure1Shim.code k) (hal : fb.toNat % 16 = 0)
include hp hal

/-- **The shim's head** (0 → 23): it copies the closure's 56 bytes at `dp` into the frame at `fb + 64` (each of the
seven words at `fb + 64 + 8 w` is the closure's word at `dp + 8 w`) and calls the spawn hooks with RDI the copy; RBX
`dp`, RAX the closure's word at 48; RBP, R12 to R15 and DF kept. Its steps read the frame and the closure's bytes and
write only the frame, each from a directive of the shim (`CodePc`). -/
theorem shHead_run (hfn : NoWrap fb 176) {u : MachineState} (hu : ShEntry k fb dp u)
    (hdm : Mapped u.data.dmem dp 56) (hdn : NoWrap dp 56)
    (hap : Apart fb 176 dp 56) :
    Eventually (fun s P ↦ step1Acc (fun q ↦ InRange fb 176 q ∨ InRange dp 56 q) (InRange fb 176) Host.exe s P ∧
        CodePc s.pc)
      (fun st ↦ ShAt k fb 23 st ∧ reg st.data .rdi = fb + 64#64 ∧ reg st.data .rbx = dp ∧
        reg st.data .rax = BitVec.ofNat 64 (wordOf u.data.dmem (dp + 48#64) 8) ∧
        reg st.data .rbp = reg u.data .rbp ∧ reg st.data .r12 = reg u.data .r12 ∧
        reg st.data .r13 = reg u.data .r13 ∧ reg st.data .r14 = reg u.data .r14 ∧
        reg st.data .r15 = reg u.data .r15 ∧ st.data.df = u.data.df ∧
        ∀ w < 7, WordAt st.data.dmem (fb + 64#64 + BitVec.ofNat 64 (8 * w)) 8
          (wordOf u.data.dmem (dp + BitVec.ofNat 64 (8 * w)) 8)) u := by
  have hwf : (envSh fb dp u.data).WFRo :=
    Env.wf_of_ro ⟨⟨hu.mapped, hfn⟩, ⟨hdm, hdn⟩, trivial⟩ fun r r' b b' n n' hro hne hb hb' ↦ by
      match r, r', hb, hb' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, hb, hb' => cases hb; cases hb'; exact hap
      | 0, _ + 2, _, hb' => simp at hb'
      | 1, _, _, _ => exact absurd (List.mem_singleton_self 1) hro
      | _ + 2, _, hb, _ => simp at hb
  have hm : Match (envSh fb dp u.data) shEntry u.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show rspOf u.data = fb + BitVec.ofInt 64 168
          rw [hu.rsp]; rfl,
        by show reg u.data .rdi = dp + BitVec.ofInt 64 0
           rw [hu.rdi, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial
      ⟨shAlign_ok rfl hal, trivial⟩ trivial
  -- the closure's words, as the copy's loads read them
  have hld : ∀ w < 7, (Sym.load 1 (8 * w) 8).eval (envSh fb dp u.data) =
      BitVec.ofNat 64 (wordOf u.data.dmem (dp + BitVec.ofNat 64 (8 * w)) 8) := fun w hw ↦
    Hrk.load_eval rfl ⟨fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hdm (8 * w + i) (by omega), rfl⟩
  refine walkOk hp shHead hwf (fun r b n hb i hi ↦ ?_) (fun r b n hb hro i hi ↦ ?_) hu.pc hm ⟨trivial, trivial⟩
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨⟨hq, ?_, fun i hi ↦ hs.kept_ro hwf _ (hu.mapped i hi)⟩, ?_, ?_, ?_,
      hs.regs .rbp _ rfl, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, hs.regs .r14 _ rfl, hs.regs .r15 _ rfl,
      hs.df, fun w hw ↦ ?_⟩, trivial⟩
    (C := fun _ ↦ True) (fun _ _ ↦ trivial) (fun j _ hj ↦ codePc_of hp (by simp [startCodes]) hj) trivial
  · match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_ofNat hi (by decide))
    | 1, hb => cases hb; exact .inr (inRange_ofNat hi (by decide))
    | _ + 2, hb => simp at hb
  · match r, hb with
    | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
    | 1, _ => exact absurd (List.mem_singleton_self 1) hro
    | _ + 2, hb => simp at hb
  · refine (hs.regs .rsp _ rfl).trans ?_
    show fb + BitVec.ofInt 64 0 = fb
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · exact (hs.regs .rdi _ rfl).trans (by show fb + BitVec.ofInt 64 64 = _; rfl)
  · refine (hs.regs .rbx _ rfl).trans ?_
    show dp + BitVec.ofInt 64 0 = dp
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · exact (hs.regs .rax _ rfl).trans (Hrk.load_eval rfl ⟨fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hdm (48 + i) (by omega), rfl⟩)
  · -- the copy's bytes at `64 + 8 w + i` are the last writes of byte `i` of the load of the closure's word `w`
    have h := word_sym_at hs (r := 0) (o := 64 + 8 * w) (v := .load 1 (8 * w) 8) rfl (by omega)
      (by revert w; decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rwa [hld w hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt8 _ _)] at h

/-- **After the spawn hooks** (24 → the pool loop's call at 26): on the frame alone; RDI and RSI the frame's words at
`fb + 96` and `fb + 104` (the copied closure's words at 32 and 40); DF kept. -/
theorem shLoop_run (hnw : fb.toNat + 176 ≤ 2 ^ 64) {u : MachineState} (hu : ShAt k fb 24 u) :
    Eventually (FAcc fb 176) (fun st ↦ ShAt k fb 26 st ∧ Saved u.data st.data ∧
      reg st.data .rdi = BitVec.ofNat 64 (wordOf u.data.dmem (fb + 96#64) 8) ∧
      reg st.data .rsi = BitVec.ofNat 64 (wordOf u.data.dmem (fb + 104#64) 8) ∧ st.data.df = u.data.df) u :=
  fwalk (ret := 0) hp shLoop hnw hu.pc hu.mapped
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 0
      rw [hu.rsp, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial
      ⟨shAlign_ok rfl hal, trivial⟩ trivial) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨⟨hq, (leaf_ptr (o := 0) hs rfl).trans (by rw [BitVec.add_zero]),
      leaf_mapped hnw hu.mapped hs⟩, leaf_saved hs rfl rfl rfl rfl rfl,
      (hs.regs .rdi _ rfl).trans (load_frame hu.mapped (by omega)),
      (hs.regs .rsi _ rfl).trans (load_frame hu.mapped (by omega)), hs.df⟩, trivial⟩

end

end

end ProverAsm.Threads.Start.Hooks

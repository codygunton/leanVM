module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Get
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.Exit
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Execute.WalkMem.Loop

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): the bits' loop

`for j in 0..nbits { m.put(bb + j, word_bit(v, j))? }`, `Machine::put` inlined:

| directive | what |
|---|---|
| `2100` (`.LBB484_345`) | `bb` (EDX) to `1408(%rsp)`; `nbits` (EBX) `0`: `242`; else `nbits` to `720(%rsp)`, RBP `0` |
| `2109` (`.LBB484_347`) | the loop's head, `j` in RBP: the word's lanes (`112`, `120`, `96`) copied to `144(%rsp)`, the bit `144(%rsp, 8 (j >> 6)) >> j & 1` to `1024(%rsp)`, `0` to `1032` and `1040` |
| `2161` (`.LBB484_356`) | `j + 1`; below `720(%rsp)`: `2109`, else `242` |

The loop's invariant at its head is `AtLoop` (the first `j` bits put, `putEach`); `loop_run` runs it
to its end (`EndAt`), given the body (`AtLoop j` to `AtLoop (j + 1)` or the end). `start_step` is
`2100`'s walk (`w2100`); `EndAt.post` gives `HintPost` from the model's `runHint`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putEach runHint)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

@[expose] public section

/-! ## The model -/

/-- **A run that failed fails longer.** -/
theorem putEach_error_le {T : Type} (x : Mem T) (b : Nat) (f : Nat → E) {n n' : Nat} {e : Fault}
    (h : putEach x b n f = .error e) (hle : n ≤ n') : putEach x b n' f = .error e := by
  induction hle with
  | refl => exact h
  | step _ ih => rw [putEach_succ, ih]; rfl

/-! ## The handler's end -/

/-- **A hint handler's end, the model's `Mem` `res`**: `HintPost` but for the model, `runHint`'s
`Mem` replaced by `res`: at `242` with the loop at a state `s'` holding `res`'s `Mem`, the run and
the rest of `s`; or at the error exit (`7658`) with `res` an error; or a stop. -/
def EndAt [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData)
    (res : Except Fault (Mem GPow)) (st : MachineState) : Prop :=
  (KeepsLocals c true m st.data ∧
    ((st.pc = Host.addrOf (k + 242) ∧ ∃ s' : LS, On c s' L st.data ∧ Step c s s' [] m st.data ∧
        res = .ok s'.mem ∧ s'.r = s.r ∧ Same s s') ∨
      (st.pc = Host.addrOf (k + 7658) ∧ ∃ (s' : LS) (eb : List Region) (f : Fault),
        On c s' L st.data ∧ Step c s s' eb m st.data ∧ ErrFor c st.data.dmem eb (SegWalk.faultTag f) ∧
        (∀ b ∈ eb, b ∉ s'.blocks) ∧ res = .error f ∧ s'.ks = s.ks ∧ s'.es = s.es))) ∨
    FailStop ((∃ f, res = .error f) ∧ c.Wide) st

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **`HintPost` from the end**, `runHint` the model's `res` with the run kept. -/
theorem EndAt.post {res : Except Fault (Mem GPow)} {st : MachineState}
    (h : EndAt c k s L m res st) {hint : RHint} {sid : Nat}
    (hrun : runHint s.mem s.r hint sid = res.map (·, s.r)) : HintPost c k s L hint sid m st := by
  rcases h with ⟨kl, ⟨hpc, s', hon, hstep, hres, hr, hks, hes, hrh, hhk⟩ | ⟨hpc, s', eb, f, hon,
    hstep, herr, hfresh, hres, hks, hes⟩⟩ | hstop
  · refine .inl ⟨kl, .inl ⟨hpc, s', hon, hstep, ?_, hks, hes, hrh, hhk⟩⟩
    rw [hrun, hres, hr]; rfl
  · refine .inl ⟨kl, .inr ⟨hpc, s', eb, f, hon, hstep, herr, hfresh, ?_, hks, hes⟩⟩
    rw [hrun, hres]; rfl
  · exact .inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, by rw [hrun, he]; rfl⟩))

/-- **A fault exit is an end**, the model failing: after a step from `s` to `s1` (at `m1`), a fault
exit of `f`'s tag from `s1` at a machine `m2` of `m1`'s memory and RSP. -/
theorem EndAt.of_fault {s1 : LS} {m1 m2 : MachineData} (hon : On c s L m) (hon1 : On c s1 L m1)
    (h1 : Step c s s1 [] m m1) (kl1 : KeepsLocals c true m m1)
    (hsame : s1.ks = s.ks ∧ s1.es = s.es) {st : MachineState}
    {ft : Nat} (h : FaultPost c k s1 L ft m2 st) (hd : m1.dmem = m2.dmem)
    (hr : rspOf m1 = rspOf m2) {f : Fault} (htf : ft = SegWalk.faultTag f := by rfl) :
    EndAt c k s L m (.error f) st := by
  subst htf
  rcases h with ⟨hpc, kl, s', eb, hon', hstep, herr, hfresh, hks, hes⟩ | hstop
  · exact .inl ⟨kl1.trans (kl.congr hd), .inr ⟨hpc, s', eb, f, hon',
      Step.trans hon hon1 h1 (hstep.congr hd hr), herr, hfresh, rfl, hks.trans hsame.1,
      hes.trans hsame.2⟩⟩
  · exact .inr (hstop.with ⟨_, rfl⟩)

/-! ## The loop's states -/

/-- **At the loop's start** (`.LBB484_345`, 2100), from the entry `m` at `s`: the loop at `s1`
holding `x0` (`bits_base`'s `Mem`), a `Step` from `s`, the locals kept, the run and the rest of
`s`; the word `v`'s lanes at slots `112`, `120`, `96` (`507`/`1720`'s stores), RBX `nbits`, RDX the
bits' base `bb`. -/
def AtStart (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow) (v : E)
    (bb nbits : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2100) ∧ ∃ s1 : LS, On c s1 L st.data ∧ Step c s s1 [] m st.data ∧
    KeepsLocals c true m st.data ∧ s1.mem = x0 ∧ s1.r = s.r ∧ Same s s1 ∧
    WordAt st.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
    WordAt st.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
    WordAt st.data.dmem (c.slot 96) 8 v.c2.lane.toNat ∧
    reg st.data .rbx = BitVec.ofNat 64 nbits ∧ reg st.data .rdx = BitVec.ofNat 64 bb

/-- **At the loop's head** (`.LBB484_347`, 2109), bit `j < nbits` next: the loop at `s'`, a `Step`
from `s`, the locals kept, `s'`'s `Mem` the first `j` bits put from `x0` at `bb` (`putEach`), the
run and the rest of `s`; the word's lanes at slots `112`, `120`, `96`, `bb` at `1408`, `nbits` at
`720` (`w2100`'s stores, `2103` and `2107`), RBP `j`. -/
def AtLoop (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (x0 : Mem GPow) (v : E)
    (bb nbits j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2109) ∧ j < nbits ∧ ∃ s' : LS, On c s' L st.data ∧
    Step c s s' [] m st.data ∧ KeepsLocals c true m st.data ∧
    putEach x0 bb j (bitOf v) = .ok s'.mem ∧ s'.r = s.r ∧ Same s s' ∧
    WordAt st.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
    WordAt st.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
    WordAt st.data.dmem (c.slot 96) 8 v.c2.lane.toNat ∧
    WordAt st.data.dmem (c.slot 1408) 8 bb ∧ WordAt st.data.dmem (c.slot 720) 8 nbits ∧
    reg st.data .rbp = BitVec.ofNat 64 j

/-! ## The loop -/

/-- **The loop runs to its end**, given its body: from the head at bit `j`, the head at bit
`j + 1` or the end. -/
theorem loop_run {x0 : Mem GPow} {v : E} {bb nbits : Nat}
    (body : ∀ j st, AtLoop c k s L m x0 v bb nbits j st → Eventually (step1 Host.exe)
      (fun st' ↦ AtLoop c k s L m x0 v bb nbits (j + 1) st' ∨
        EndAt c k s L m (putEach x0 bb nbits (bitOf v)) st') st) :
    ∀ j st, AtLoop c k s L m x0 v bb nbits j st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach x0 bb nbits (bitOf v))) st := by
  suffices h : ∀ d j st, nbits - j = d → AtLoop c k s L m x0 v bb nbits j st →
      Eventually (step1 Host.exe) (EndAt c k s L m (putEach x0 bb nbits (bitOf v))) st from
    fun j st ↦ h _ j st rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j st hd hA
    refine (body j st hA).bind fun st' h' ↦ ?_
    rcases h' with h' | h'
    · exact ih (nbits - (j + 1)) (by have := hA.2.1; omega) (j + 1) st' rfl h'
    · exact .done _ h'


#guard_axioms loop_run

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

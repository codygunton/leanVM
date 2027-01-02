module

public import ProverX64V3Clmul.Runtime.SpKeep
public import ProverX64V3Clmul.Runtime.BodyStep
public import Bridge.ProverAsm.Statement.Commit.X64
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# A function's frame along its own states in one execution (x86-64)

A long function reaches a place by loops and calls, and a walk of all of it is dear. Its frame needs no walk: no own instruction after the prologue writes RSP, and each call returns with RSP restored.

- **`OwnRun`**: from the place `i` to the place `n` of an execution, each leg is one machine step from an own instruction that is no call, or it is an own call with all of the callee, to a return of it (`Back`). The runtime's state changes at a call only;
- `CallKeeps F`: what a leg of a call needs of the callee: the direction flag stays clear, and the bytes of `F` that are mapped and not the runtime's stay so;
- **`OwnRun.frame`**: at the place `n`, RSP is as at the place `i`, the direction flag is clear, and the bytes of `F` are mapped and not the runtime's. The premise on the own instructions is a check of the function's text (`flatInstr`);
- **`OwnRun.runtime`**: also the runtime's state (`RtAt`) and the bytes of `Ro` (read-only data) are carried, if no own step writes them (`StoreOff`) and each callee returns with them (`CallOk`);
- `CallKeeps.of_saved`, `CallKeeps.of_rtPost`, `CallKeeps.of_dispatch`: the postconditions of the three kinds of contracts give `CallKeeps`. `CallOk.of_rtPost` and `CallOk.of_standard` give `CallOk`.
-/

namespace ProverX64V3Clmul.Runtime.SpKeep

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit (Trace StepTo Back)

@[expose] public section

/-- **The legs of a function's own run**, from the place `i` to the place `n` of the execution `t`. `code` is the function's text, placed at `k`, and `B` has the directives that the run may use. `St` holds of each own step, and `Ca` of each call,
from the callee's entry to its return. The runtime's state is `σ₀` at the start. -/
inductive OwnRun [Host] (code : List Directive) (k : Nat) (B : Nat → Prop) (St : RtState → MachineData → MachineData → Prop)
    (Ca : RtState → RtState → MachineData → MachineData → Prop) (t : Nat → MachineState) (i : Nat) (σ₀ : RtState) : Nat → RtState → Prop
  | start : OwnRun code k B St Ca t i σ₀ i σ₀
  /-- One step of an own instruction that is no call. -/
  | step {n j : Nat} {σ : RtState} {ins : Instr} : OwnRun code k B St Ca t i σ₀ n σ → B j → code[j]? = some (.instr ins) → isCall ins = false →
      (t n).pc = Host.addrOf (k + j) → St σ (t n).data (t (n + 1)).data → OwnRun code k B St Ca t i σ₀ (n + 1) σ
  /-- An own call and all of the callee, from its entry (the place `n + 1`) to its return (the place `r`). -/
  | call {n j r : Nat} {σ σ' : RtState} {ins : Instr} : OwnRun code k B St Ca t i σ₀ n σ → B j → code[j]? = some (.instr ins) → isCall ins = true →
      (t n).pc = Host.addrOf (k + j) → n + 1 < r → Back (t (n + 1)) (t r) → Ca σ σ' (t (n + 1)).data (t r).data → OwnRun code k B St Ca t i σ₀ r σ'

/-- **What a callee does to the caller's bytes `F`**: a clear direction flag stays clear, and each byte of `F` that is mapped and not the runtime's stays so. -/
def CallKeeps (F : BitVec 64 → Prop) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  (m.df = false → m'.df = false) ∧ ∀ p, F p → (m.dmem.get? p).isSome → ¬ σ.own p → (m'.dmem.get? p).isSome ∧ ¬ σ'.own p

/-- An own step writes no byte of the runtime's memory and none of `Ro`. -/
def StoreOff (Ro : BitVec 64 → Prop) (σ : RtState) (m m' : MachineData) : Prop := ∀ p, σ.own p ∨ Ro p → m'.dmem.get? p = m.dmem.get? p

/-- **What a callee returns with**: the caller's bytes `F` and the read-only bytes `Ro` as `CallKeeps`, the runtime's state in the new memory, and the bytes of `Ro` with their values. -/
def CallOk [Host] (rt : Runtime) (F Ro : BitVec 64 → Prop) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  CallKeeps (fun p ↦ F p ∨ Ro p) σ σ' m m' ∧ RtAt rt σ' m'.dmem ∧ ∀ p, Ro p → m'.dmem.get? p = m.dmem.get? p

/-- Each instruction at a directive of `B` is a call, or it does not write RSP or the direction flag and is no return. -/
def FlatOn (code : List Directive) (B : Nat → Prop) : Prop := ∀ j ins, B j → code[j]? = some (.instr ins) → (flatInstr ins || isCall ins) = true

/-- The check of `FlatOn` on a part of the text. -/
def flatPart (l : List Directive) : Bool := l.all fun d ↦ match d with
  | .instr ins => flatInstr ins || isCall ins
  | _ => true

end

public section

/-- `flatPart` on the `n` directives from `lo`. -/
theorem flatOn_of_part {code : List Directive} {lo n : Nat} (h : flatPart ((code.drop lo).take n) = true) : FlatOn code fun j ↦ lo ≤ j ∧ j < lo + n := fun j ins ⟨h1, h2⟩ hj ↦ by
  have hm : Kraken.Directive.instr ins ∈ (code.drop lo).take n := by
    refine List.mem_of_getElem? (i := j - lo) ?_
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]
    exact hj
  exact List.all_eq_true.1 h _ hm

theorem FlatOn.or {code : List Directive} {B B' : Nat → Prop} (h : FlatOn code B) (h' : FlatOn code B') : FlatOn code fun j ↦ B j ∨ B' j :=
  fun j ins hb hj ↦ hb.elim (h j ins · hj) (h' j ins · hj)

section contracts
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {F : BitVec 64 → Prop}

omit [Host] in
/-- A callee that does not call the runtime. -/
theorem CallKeeps.of_saved (h : Saved m m') (hdf : m.df = false → m'.df = false) : CallKeeps F σ σ m m' :=
  ⟨hdf, fun p _ h1 h2 ↦ ⟨h.2 p h1, h2⟩⟩

/-- **A callee with the postcondition `RtPost`**, that is given (`G`) no byte of `F`. -/
theorem CallKeeps.of_rtPost {G : BitVec 64 → Prop} (h : RtPost rt S σ σ' G m m') (hG : NoGift σ σ' m ∨ ∀ p, F p → ¬ G p) (hdf : m.df = false → m'.df = false) :
    CallKeeps F σ σ' m m' := by
  obtain ⟨hs, -, -, -, ho, -⟩ := h
  refine ⟨hdf, fun p hF hp hn ↦ ⟨hs.2 p (fun h ↦ h.elim hn id) hp, fun ho' ↦ ?_⟩⟩
  have hu : ¬ (m.dmem.get? p).isNone := by
    rw [Option.isNone_iff_eq_none]
    exact fun e ↦ by rw [e] at hp; cases hp
  rcases hG with hG | hG
  · exact (hG p ho').elim hn hu
  · exact (ho p ho').elim hn (·.elim hu (hG p hF))

/-- **`CallOk` from the postcondition `RtPost`**: the callee is given no byte of the caller's `F` (or it gives the runtime nothing), and no byte of `Ro`. At the call `Ro` is mapped, not the runtime's, and off the callee's stack. -/
theorem CallOk.of_rtPost {G Ro : BitVec 64 → Prop} (h : RtPost rt S σ σ' G m m') (hG : NoGift σ σ' m ∨ ∀ p, F p → ¬ G p) (hdf : m.df = false → m'.df = false)
    (hRo : ∀ p, Ro p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratch m S p ∧ ¬ G p) : CallOk rt F Ro σ σ' m m' := by
  have hF : CallKeeps F σ σ' m m' := .of_rtPost h hG hdf
  have hR : CallKeeps Ro σ σ' m m' := .of_rtPost h (.inr fun p hp ↦ (hRo p hp).2.2.2) hdf
  refine ⟨⟨hdf, fun p hp ↦ hp.elim (hF.2 p) (hR.2 p)⟩, ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩, fun p hp ↦ h.2.2.2.1 p ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hRo p hp
  rintro (h' | h' | h' | h')
  · exact h2 h'
  · exact h3 h'
  · exact h4 h'
  · rw [Option.isNone_iff_eq_none.1 h'] at h1
    cases h1

/-- **`standard`'s postcondition gives `CallOk`**, also with its result in the caller's `F`: it gives the runtime nothing. -/
theorem CallOk.of_standard {Ro : BitVec 64 → Prop} {dim : Nat} (h : StandardPost rt S σ dim m m')
    (hRo : ∀ p, Ro p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratch m S p ∧ ¬ InRange (reg m .rdi) nttBytes p) : ∃ σ', CallOk rt F Ro σ σ' m m' :=
  let ⟨σ', _, _, h1, h2, h3, _⟩ := h
  ⟨σ', .of_rtPost h1 (.inl h2) (fun _ ↦ h3) hRo⟩

/-- **A callee that dispatches to the pool**, with `F` off the blocks that it frees and off the workers' scratch lines. -/
theorem CallKeeps.of_dispatch {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {freed : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat}
    (h : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m') (hs : SavedOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRegions freed p) m m')
    (hF : ∀ p, F p → ¬ InRegions (freed ++ sc.blocks T) p) (hdf : m.df = false → m'.df = false) : CallKeeps F σ σ' m m' := by
  obtain ⟨-, -, -, -, -, -, ho, -⟩ := h
  refine ⟨hdf, fun p hp h1 hn ↦ ?_⟩
  have hu : ¬ (m.dmem.get? p).isNone := by
    rw [Option.isNone_iff_eq_none]
    exact fun e ↦ by rw [e] at h1; cases h1
  refine ⟨hs.2 p ?_ h1, fun ho' ↦ (ho p ho').elim hn (·.elim hu (hF p hp))⟩
  rintro ((h | h | ⟨i, hi, hr⟩) | ⟨r, hr, hr'⟩)
  · exact hn h
  · exact hu h
  · exact hF p hp ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩), hr⟩
  · exact hF p hp ⟨r, List.mem_append_left _ hr, hr'⟩

end contracts

section run
variable [Host] {code : List Directive} {k : Nat} {B : Nat → Prop} {t : Nat → MachineState} {i n : Nat} {σ₀ σ : RtState}
  {St : RtState → MachineData → MachineData → Prop} {Ca : RtState → RtState → MachineData → MachineData → Prop} {F Ro : BitVec 64 → Prop}

private theorem prog_get (hp : Placed code k) {j : Nat} {ins : Instr} (hj : code[j]? = some (.instr ins)) : Host.prog[k + j]? = some (.instr ins) :=
  hp.1.getElem?_of hj rfl

/-- An own step that is no call, in an execution: it keeps RSP, a clear direction flag, and the mapped memory. -/
private theorem step_keeps (hp : Placed code k) (ht : Trace t) {j : Nat} {ins : Instr} (hj : code[j]? = some (.instr ins)) (hf : (flatInstr ins || isCall ins) = true)
    (hc : isCall ins = false) (hpc : (t n).pc = Host.addrOf (k + j)) :
    Sp (rspOf (t n).data) (t n).data.df (t (n + 1)).data ∧ Kept (t n).data.dmem (t (n + 1)).data.dmem := by
  rw [hc, Bool.or_false] at hf
  rcases ht n with ⟨⟨Q, hs⟩, hto⟩ | ⟨-, e⟩
  · have hl : ¬ Host.library.entry (t n).pc := hpc ▸ instr_off (prog_get hp hj)
    have h1 := (hs.resolve_left fun h ↦ hl h.1).2
    exact ⟨(hto _ (.inr ⟨hl, step1_flat (prog_get hp hj) hf hpc h1⟩)).2, hto _ (.inr ⟨hl, step1_mapped h1⟩)⟩
  · rw [e]
    exact ⟨⟨rfl, rfl⟩, fun _ h ↦ h⟩

/-- The step of an own call, in an execution: to the callee's entry, RSP 8 lower. The other case is a call that does not run (its target or its stack slot is no memory): the execution stays. -/
private theorem call_keeps (hp : Placed code k) (ht : Trace t) {j : Nat} {ins : Instr} (hj : code[j]? = some (.instr ins)) (hc : isCall ins = true)
    (hpc : (t n).pc = Host.addrOf (k + j)) :
    (Sp (rspOf (t n).data - 8#64) (t n).data.df (t (n + 1)).data ∧ Kept (t n).data.dmem (t (n + 1)).data.dmem ∧
      SameOutside (t n).data.dmem (t (n + 1)).data.dmem (InRange (rspOf (t n).data - 8#64) 8)) ∨ ∀ r, n ≤ r → t r = t n := by
  rcases ht n with ⟨⟨Q, hs⟩, hto⟩ | ⟨hn, e⟩
  · have hl : ¬ Host.library.entry (t n).pc := hpc ▸ instr_off (prog_get hp hj)
    have h1 := (hs.resolve_left fun h ↦ hl h.1).2
    have h := hto _ (.inr ⟨hl, step1_call (prog_get hp hj) hc hpc h1⟩)
    exact .inl ⟨h.2.1, hto _ (.inr ⟨hl, step1_mapped h1⟩), h.2.2⟩
  · refine .inr fun r hr ↦ ?_
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ r _ ih =>
      rcases ht r with ⟨hs, -⟩ | ⟨-, e'⟩
      · exact absurd (ih ▸ hs) hn
      · exact e'.trans ih

/-- A state is not the return of itself. -/
private theorem not_back_self {s : MachineState} (h : Back s s) : False := h.ne rfl

/-- **The frame along a function's own run**: RSP is as at the start, the direction flag is clear, and the bytes of `F` are mapped and not the runtime's. -/
theorem OwnRun.frame (hp : Placed code k) (ht : Trace t) (hB : FlatOn code B) (hCa : ∀ σ σ' m m', Ca σ σ' m m' → CallKeeps F σ σ' m m')
    (h : OwnRun code k B St Ca t i σ₀ n σ) (hdf : (t i).data.df = false) (hF : ∀ p, F p → ((t i).data.dmem.get? p).isSome ∧ ¬ σ₀.own p) :
    rspOf (t n).data = rspOf (t i).data ∧ (t n).data.df = false ∧ ∀ p, F p → ((t n).data.dmem.get? p).isSome ∧ ¬ σ.own p := by
  induction h with
  | start => exact ⟨rfl, hdf, hF⟩
  | step _ hb hj hc hpc _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨⟨h4, h5⟩, h6⟩ := step_keeps hp ht hj (hB _ _ hb hj) hc hpc
    exact ⟨h4.trans h1, h5.trans h2, fun p hp ↦ ⟨h6 p (h3 p hp).1, (h3 p hp).2⟩⟩
  | @call n _ r _ _ _ _ hb hj hc hpc hr hback hca ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rcases call_keeps hp ht hj hc hpc with ⟨⟨h4, h5⟩, h6, -⟩ | hst
    · obtain ⟨h7, h8⟩ := hCa _ _ _ _ hca
      refine ⟨?_, h7 (h5.trans h2), fun p hp ↦ h8 p hp (h6 p (h3 p hp).1) (h3 p hp).2⟩
      rw [hback.2, show rspOf _ = _ from h4, BitVec.sub_add_cancel, h1]
    · rw [hst (n + 1) (by omega), hst r (by omega)] at hback
      exact (not_back_self hback).elim

omit [Host] in
/-- The runtime's state survives a change of memory that keeps the mapped bytes, its own bytes, and its GOT slots. -/
theorem _root_.ProverAsm.Runtime.RtAt.of_keep [Host] {rt : Runtime} {d d' : DataMem} (h : RtAt rt σ d) (hk : Kept d d') (ho : ∀ p, σ.own p → d'.get? p = d.get? p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) : RtAt rt σ d' :=
  ⟨rt.inv_frame σ d d' h.1 ho, ⟨h.2.1.1, h.2.1.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((h.2.1.2.2 b hb).1 i hi), (h.2.1.2.2 b hb).2⟩⟩,
    fun l hl ↦ ⟨(h.2.2.1 l hl).1.of_agree (hg l hl), (h.2.2.1 l hl).2⟩, h.2.2.2⟩

/-- **The frame and the runtime's state along a function's own run**, if no own step writes the runtime's memory or a byte of `Ro`, and each callee returns with the runtime's state and the bytes of `Ro`. The 8 bytes below RSP, where a call
writes the return address, are bytes of `F`, and none of `Ro`. -/
theorem OwnRun.runtime {rt : Runtime} (hp : Placed code k) (ht : Trace t) (hB : FlatOn code B) (h : OwnRun code k B (StoreOff Ro) (CallOk rt F Ro) t i σ₀ n σ)
    (hdf : (t i).data.df = false) (hF : ∀ p, F p ∨ Ro p → ((t i).data.dmem.get? p).isSome ∧ ¬ σ₀.own p) (hrt : RtAt rt σ₀ (t i).data.dmem)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, Ro (gotAddr l + BitVec.ofNat 64 i)) (hslot : ∀ p, InRange (rspOf (t i).data - 8#64) 8 p → F p ∧ ¬ Ro p) :
    RtAt rt σ (t n).data.dmem ∧ ∀ p, Ro p → (t n).data.dmem.get? p = (t i).data.dmem.get? p := by
  have key : ∀ {n σ}, OwnRun code k B (StoreOff Ro) (CallOk rt F Ro) t i σ₀ n σ →
      rspOf (t n).data = rspOf (t i).data ∧ (t n).data.df = false ∧ ∀ p, F p ∨ Ro p → ((t n).data.dmem.get? p).isSome ∧ ¬ σ.own p :=
    fun h ↦ h.frame hp ht hB (fun _ _ _ _ h ↦ h.1) hdf hF
  induction h with
  | start => exact ⟨hrt, fun _ _ ↦ rfl⟩
  | step h' hb hj hc hpc hst ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨-, h6⟩ := step_keeps hp ht hj (hB _ _ hb hj) hc hpc
    exact ⟨h1.of_keep h6 (fun p hp ↦ hst p (.inl hp)) fun l hl i hi ↦ hst _ (.inr (hgot l hl i hi)), fun p hp ↦ (hst p (.inr hp)).trans (h2 p hp)⟩
  | @call n _ r _ _ _ h' hb hj hc hpc hr hback hca ih =>
    obtain ⟨h1, h2⟩ := ih
    rcases call_keeps hp ht hj hc hpc with ⟨-, -, h7⟩ | hst
    · refine ⟨hca.2.1, fun p hp ↦ (hca.2.2 p hp).trans ((h7 p fun hr ↦ ?_).trans (h2 p hp))⟩
      rw [(key h').1] at hr
      exact (hslot p hr).2 hp
    · rw [hst (n + 1) (by omega), hst r (by omega)] at hback
      exact (not_back_self hback).elim

end run

end

end ProverX64V3Clmul.Runtime.SpKeep

#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.CallKeeps.of_rtPost
#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.CallOk.of_standard
#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.CallKeeps.of_dispatch
#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.OwnRun.frame
#guard_axioms ProverX64V3Clmul.Runtime.SpKeep.OwnRun.runtime

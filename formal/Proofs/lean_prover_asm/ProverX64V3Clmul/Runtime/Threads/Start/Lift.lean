import ProverX64V3Clmul.Runtime.Threads.Start.Statement
import ProverX64V3Clmul.Runtime.Threads.Start.Segs
import ProverX64V3Clmul.Runtime.Threads.Start.TSegs
import ProverX64V3Clmul.Runtime.Threads.Start.Access
import ProverX64V3Clmul.Runtime.Threads.Start.TextOff

/-!
# The start's segments as steps within the rely (threads, a thread's start)

A run of steps that read and write only bytes `X` that the rely keeps (`StartHyp.keep`, `X` in the kept bytes `Kp`)
and that the thread alone writes (`StartHyp.wr`, `X` in `StartWr`), none of `F`, is a run of `StepAt` steps
(`eventually_stepAt_start`): the other threads' moves leave `X` as it is, so the thread's view agrees with its own
memory there. The frame segments of the loop head (`Start/Segs.lean`) and of `thread_start` (`Start/TSegs.lean`) are
such runs, the frame being in the thread's stack (`frame_stepAt`).

The kept bytes `Kp` are those of a span of the start (`KeptIn`): `StartKeptB` while the box is live (`KeptIn.b`, the
default of the lemmas' last argument), `StartKept` after the box's free (`KeptIn.a`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt)

/-- **The bytes the others keep, over a span of the start**: they hold the thread's stack and are among the bytes kept
while the box is live (so the start reads them within `StartRd`), the image's words among them. Before the box's
free they are `StartKeptB` (`KeptIn.b`), after it `StartKept` (`KeptIn.a`). -/
structure KeptIn [Kraken.Labels] (L : PoolLayout) (i : Nat) (box tp dp p wp np : BitVec 64) (nl num : Nat)
    (Kp : BitVec 64 → Prop) : Prop where
  stk : ∀ q, InRange (L.stack i).1 (L.stack i).2 q → Kp q
  sub : ∀ q, Kp q → StartKeptB L i box tp dp p wp np nl num q
  img : ∀ q, StartImage q → Kp q

/-- The bytes kept while the box is live. -/
theorem KeptIn.b [Kraken.Labels] {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat} :
    KeptIn L i box tp dp p wp np nl num (StartKeptB L i box tp dp p wp np nl num) :=
  ⟨fun _ h ↦ .inl h, fun _ h ↦ h, fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))⟩

/-- The bytes kept after the box's free. -/
theorem KeptIn.a [Kraken.Labels] {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat} :
    KeptIn L i box tp dp p wp np nl num (StartKept L i box tp dp p wp np nl num) :=
  ⟨fun _ h ↦ .inl h, fun _ h ↦ h.toB, fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tp : BitVec 64}

/-- **A confined run on kept bytes is a run within `R`**: its steps read only `Rd` and write only `Wr`, which `R` keeps
(`K`), `Wr` written by the thread alone (`W`), none of `F`, listed in `wl`; each step off the C library's places once
a step at one, which leaves the state as it is, is dropped (`Eventually.offText`, from the library's text). -/
theorem eventually_stepAt_start {K W Rd Wr : BitVec 64 → Prop} {wl : List (BitVec 64)}
    (hlib : TextOk lib) (hy : StartHyp Call Lg R tp K W)
    (hK : ∀ q, Rd q ∨ Wr q → K q) (hW : ∀ q, Wr q → W q) (hD : DtorsWhole Wr) (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q)
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1AccP Rd Wr) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  Lift.eventually_stepAt (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q hq)).symm)
    (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr hW hD d₁ d₂ e₁ e₂ hR h₁ h₂ fun q hq ↦ (hag q (.inr hq)).symm)
    hwl hF ((h.offText hlib fun _ _ h ↦ Kraken.Effects.AllAcc.all h.1).of_imp fun _ _ h ↦ ⟨h.1.1, h.2⟩)

/-- **A frame segment is a run within `R`**: its steps read and write only the `n` bytes at `b`, which are in the
thread's stack (`L.stack i`), none of `F`, listed in `wl`. The loop head's segments (`HAcc`, 128 bytes) and
`thread_start`'s (`ThreadStart.TAcc`, 88 bytes) are such runs. -/
theorem frame_stepAt {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat} {b : BitVec 64}
    {n : Nat} {wl : List (BitVec 64)} (hlib : TextOk lib) {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1AccP (InRange b n) (InRange b n)) Q s)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start hlib hy (fun q hq ↦ hKi.stk q (hst q (hq.elim id id))) (fun q hq ↦ .inl (hst q hq))
    (.apart hD) hwl hF h

/-- **A frame segment that also reads kept bytes is a run within `R`**: its steps read the `n` bytes at `b` and the `m`
bytes at `a`, and write only the frame, which is in the thread's stack, none of `F`, listed in `wl`; `R` keeps the `m`
bytes (`Kp`: a GOT slot of `StartImage`). The calls through the GOT (`Start/CallSites.lean`'s `got_call`). -/
theorem frameRo_stepAt {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat} {b a : BitVec 64}
    {n m : Nat} {wl : List (BitVec 64)} (hlib : TextOk lib) {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hK : ∀ q, InRange a m q → Kp q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1AccP (fun q ↦ InRange b n q ∨ InRange a m q) (InRange b n)) Q s)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start hlib hy
    (fun q hq ↦ hq.elim (fun h ↦ h.elim (fun h ↦ hKi.stk q (hst q h)) (hK q)) fun h ↦ hKi.stk q (hst q h))
    (fun q hq ↦ .inl (hst q hq)) (.apart hD) hwl hF h

/-- **A confined run on kept bytes is a run within `R` that reads atomically** (`eventually_stepAt_start` with
`AtomAt`): it reads only `Rd ∪ Wr`'s kept bytes, on which memories that `R` relates agree; any `W'`. -/
theorem eventually_stepA_start {K W Rd Wr W' : BitVec 64 → Prop} {wl : List (BitVec 64)}
    (hlib : TextOk lib) (hy : StartHyp Call Lg R tp K W)
    (hK : ∀ q, Rd q ∨ Wr q → K q) (hW : ∀ q, Wr q → W q) (hD : DtorsWhole Wr) (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q)
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1AccP Rd Wr) Q s) :
    Eventually (Lift.StepA lib Call Spawn tb F W' Rd R Lg) Q s :=
  Lift.eventually_stepA (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q hq)).symm)
    (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr hW hD d₁ d₂ e₁ e₂ hR h₁ h₂ fun q hq ↦ (hag q (.inr hq)).symm)
    hwl hF ((h.offText hlib fun _ _ h ↦ Kraken.Effects.AllAcc.all h.1).of_imp fun _ _ h ↦ ⟨h.1.1, h.2⟩)

/-- **A frame segment that may read kept bytes is a run within `R` that reads atomically** (`frame_stepAt`,
`frameRo_stepAt` with `AtomAt`): it reads the frame and the `m` bytes at `a` (kept), and writes the frame alone. -/
theorem frameRo_stepA {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat} {b a : BitVec 64}
    {n m : Nat} {wl : List (BitVec 64)} {W' : BitVec 64 → Prop}
    (hlib : TextOk lib) {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hK : ∀ q, InRange a m q → Kp q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1AccP (fun q ↦ InRange b n q ∨ InRange a m q) (InRange b n)) Q s)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (Lift.StepA lib Call Spawn tb F W' (fun q ↦ InRange b n q ∨ InRange a m q) R Lg) Q s :=
  eventually_stepA_start hlib hy
    (fun q hq ↦ hq.elim (fun h ↦ h.elim (fun h ↦ hKi.stk q (hst q h)) (hK q)) fun h ↦ hKi.stk q (hst q h))
    (fun q hq ↦ .inl (hst q hq)) (.apart hD) hwl hF h

/-- **A read-only run on kept bytes is a run within `R`**, for any `F`: it reads only bytes of `Rd`, which `R` keeps,
and writes none (the box's reads, the vtable's). -/
theorem ro_stepAt {K W Rd : BitVec 64 → Prop} (hlib : TextOk lib)
    (hy : StartHyp Call Lg R tp K W) (hK : ∀ q, Rd q → K q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1AccP Rd (fun _ ↦ False)) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start (wl := []) hlib hy (fun q hq ↦ hq.elim (hK q) False.elim) (fun _ h ↦ h.elim)
    .none (fun _ h ↦ h.elim) (fun _ _ h ↦ h) h

/-- **An access of a word the thread alone writes and `R` keeps is a run within `R`** (a thread-local word): it
reads and writes only the `n` bytes at `a`, kept (`K`), the thread's to write (`W`), none of `F`. -/
theorem word_stepAt {K W : BitVec 64 → Prop} {a : BitVec 64} {n : Nat}
    (hlib : TextOk lib) (hy : StartHyp Call Lg R tp K W)
    (hK : ∀ q, InRange a n q → K q) (hW : ∀ q, InRange a n q → W q) (hF : ∀ q, F q → ¬ InRange a n q)
    (hD : ∀ q, InRange a n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1AccP (InRange a n) (InRange a n)) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start (wl := DrainWalk.bytesOf a n) hlib hy (fun q hq ↦ hK q (hq.elim id id)) hW
    (.apart hD) (fun _ h ↦ DrainWalk.mem_bytesOf h) hF h

/-- **A step on a word the others may change is a step within `R`** (`DTORS`, the handle's count): from every view
that its own memory relates to, it reads anything and writes only `Wr`, none of `F`, listed in `wl`, to ends that meet
`Q`. Its end's memory is the view's after the step, so it keeps the bytes of `K` outside `Wr` as the thread's own
memory held them (`StartHyp.keep`). -/
theorem view_stepAt {K W Wr : BitVec 64 → Prop} {wl : List (BitVec 64)} (hy : StartHyp Call Lg R tp K W)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {s : MachineState} {Q : MachineState → Prop}
    (hl : ¬ lib s.pc)
    (h : ∀ d, R s.data.dmem d → Sym.step1Acc (fun _ ↦ True) Wr Host.exe (view s d) fun st ↦
      Q st ∧ SameOutside d st.data.dmem Wr) :
    StepAt lib Call Spawn tb F R Lg s fun st ↦
      Q st ∧ ∀ q, K q → ¬ Wr q → st.data.dmem.get? q = s.data.dmem.get? q :=
  .inl ⟨hl, fun d hd ↦ stepS.mono (fun st _ _ ⟨⟨hQ, hso⟩, hsp⟩ ↦
    ⟨⟨⟨st.data, ⟨hQ, fun q hK hW ↦ (hso q hW).trans (hy.keep _ _ hd q hK)⟩, hy.refl _, rfl⟩,
      fun q hq ↦ hso q (hF q hq), fun sp hs a ha hFa ↦ hF a hFa (hsp sp hs a (mem_addrs ha).1 (mem_addrs ha).2)⟩,
      changed_of _ fun a _ hne ↦ hwl a (Classical.byContradiction fun hw ↦ hne (hso a hw).symm)⟩)
    (stepS_of_step1Acc (h d hd))⟩

/-- **`DTORS`' load is a step within `R`** (`thread_start` 24, 86), from whatever view: RDI the key's word in the end's
memory (the view's; `StartHyp.mapped` keeps it mapped), the other registers and the direction flag kept, the end's
memory the view the step found (a memory `R` relates the thread's own to), and the bytes of `K` as the thread's own
memory held them. -/
theorem dtors_stepAt {K W : BitVec 64 → Prop} {k j : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
    (hj : j = 24 ∨ j = 86)
    (hy : StartHyp Call Lg R tp K W) {s : MachineState} (hpc : s.pc = Host.addrOf (k + j)) (hl : ¬ lib s.pc)
    (hf : Mapped s.data.dmem (addrOf dtorsKeyLabel) 8) (hnw : NoWrap (addrOf dtorsKeyLabel) 8) :
    StepAt lib Call Spawn tb F R Lg s fun st ↦
      (st.pc = Host.addrOf (k + j + 1) ∧
        reg st.data .rdi = BitVec.ofNat 64 (wordOf st.data.dmem (addrOf dtorsKeyLabel) 8) ∧
        (∀ r, r ≠ .rdi → reg st.data r = reg s.data r) ∧ st.data.df = s.data.df ∧
        Mapped st.data.dmem (addrOf dtorsKeyLabel) 8 ∧
        ∃ d, R s.data.dmem d ∧ ∀ q, st.data.dmem.get? q = d.get? q) ∧
      ∀ q, K q → ¬ False → st.data.dmem.get? q = s.data.dmem.get? q :=
  view_stepAt (Wr := fun _ ↦ False) (wl := []) hy (fun _ h ↦ h.elim) (fun _ _ h ↦ h) hl fun d hd ↦ by
    have hfd : Mapped d (addrOf dtorsKeyLabel) 8 := fun i hi ↦
      hy.mapped _ _ hd _ (.inl (LibcWitness.inRange_ofNat hi (by decide))) (hf i hi)
    have h := ThreadStart.dtors_step (m := { s.data with dmem := d }) hp hj hfd hnw
    rw [← hpc] at h
    exact Kraken.Effects.AllAcc.post (fun st ⟨h1, h2, h3, h4, h5⟩ ↦
      have hso : SameOutside d st.data.dmem (fun _ ↦ False) := fun q _ ↦ h5 q
      ⟨⟨h1, h2.trans (by rw [wordOf_same hso (by decide) fun _ _ h ↦ h]; rfl), h3, h4,
        mapped_same hso (by decide) (fun _ _ h ↦ h) hfd, d, hd, h5⟩, hso⟩) h

/-- **The count's `lock incq`/`lock decq` is a step within `R`** (`thread_start` 9, 60; R15 the handle `tp`), from
whatever view `d`: the count in the end's memory is the leaf's `v` on `d` (the view the step found, related to the
thread's own memory by `R`), no other byte of `d` changed, the registers and the direction flag kept, the flags as
`tNext j tCnt` gives them on `d`; and the bytes of `K` outside the count as the thread's own memory held them. -/
theorem cnt_stepAt {K W : BitVec 64 → Prop} {k j : Nat} {v : Sym}
    (hp : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
    (hj : (j = 9 ∧ v = .bin .add .W64 (.load 0 0 8) (.lit 1)) ∨ (j = 60 ∧ v = .bin .sub .W64 (.load 0 0 8) (.lit 1)))
    (hy : StartHyp Call Lg R tp K W) (hF : ∀ q, F q → ¬ InRange tp 8 q) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + j)) (hl : ¬ lib s.pc) (h15 : reg s.data .r15 = tp) (hf : Mapped s.data.dmem tp 8)
    (hnw : NoWrap tp 8) :
    StepAt lib Call Spawn tb F R Lg s fun st ↦
      (st.pc = Host.addrOf (k + j + 1) ∧ (∀ r, reg st.data r = reg s.data r) ∧ st.data.df = s.data.df ∧
        ∃ d, R s.data.dmem d ∧
          WordAt st.data.dmem tp 8 (v.eval (envF tp 8 { s.data with dmem := d } 0)).toNat ∧
          Sym.FlagsOk (envF tp 8 { s.data with dmem := d } 0) (ThreadStart.tNext j ThreadStart.tCnt).flags
            st.data.status ∧ SameOutside d st.data.dmem (InRange tp 8)) ∧
      ∀ q, K q → ¬ InRange tp 8 q → st.data.dmem.get? q = s.data.dmem.get? q :=
  view_stepAt (Wr := InRange tp 8) (wl := DrainWalk.bytesOf tp 8) hy (fun _ h ↦ DrainWalk.mem_bytesOf h) hF hl
    fun d hd ↦ by
      have hfd : Mapped d tp 8 := fun i hi ↦
        hy.mapped _ _ hd _ (.inr (LibcWitness.inRange_ofNat hi (by decide))) (hf i hi)
      have h := ThreadStart.cnt_step (m := { s.data with dmem := d }) hp hj h15 hfd hnw
      rw [← hpc] at h
      exact Kraken.Effects.AllAcc.post (fun st ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨h1, h4, h5, d, hd, h2, h6, h3⟩, h3⟩) h

end

end ProverAsm.Threads.Start

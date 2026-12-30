module

public import ProverAsm.Contract.Prove.LayoutStops
public import ProverAsm.Contract.Prove.HoldStages
public import ProverAsm.Contract.Prove.ImageHere
public import ProverX64V3Clmul.Shim.ProveExec.Link
public import ProverX64V3Clmul.Shim.ProveExec.Seg
import ProverAsm.Heavy

/-!
# `prove_execution` from directive 69 to 118: the call of `layout_of`

`layout_cut` is the stretch from the state at 69 (`At69`) through `layout_of` to 118, or to 112 when the stack is too
large. A set `H` of bytes stays held. Its one contract premise is `LayoutOfRun`. A stop of the stretch is inside the
call of `layout_of` that this run makes, for a `LayoutCause` (`LayoutStopIn`): the stretch's one other stop, a panic
before the call, is for a length that is no power of two (`PowLens`). `layout_cut_alloc` is the same from
`LayoutOfAllocSpec`: the one cause is the entry of a failed allocation (`LayoutStopAlloc`). `layout_cut_of` and
`layout_cut_image_of` take any causes `Lc` that are at stop entries. There are two uses:

- the warm route: `front_cut` in `Assembly.lean` takes the warm set as `H` and makes `At118At` from the end;
- a call that knows only the loaded image: `layout_cut_image` takes the image's fixed bytes as `H`, and its end does not
  speak of a set. It asks nothing of the pool, so the pool may be set up or not.

`cutObjs` are the bytes of the caller that the stretch reads or writes.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.ProveExec (hF At69 HeadPre RunMem)
open ProverAsm.Layout.X64.Frag (PowLens LayoutCalled)
open ProverX64V3Clmul.DispKit (Runs StopsIn eventually_tied)

@[expose] public section

/-- **`layout_of`'s entry state `m`, by the call in the stretch from `d` at 69**, with the runtime at `r`. -/
def LayoutEntry [Host] (rt : Runtime) (S k : Nat) (d : MachineData) (r : RtState) (m : MachineData) : Prop :=
  LayoutOfFormatPre rt S r (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d) m ∧ LayoutCalled k d m

/-- What `layout_of` leaves at `m'` for that call. -/
def LayoutBack [Kraken.Labels] (rt : Runtime) (S : Nat) (d : MachineData) (r : RtState) : MachineData → MachineData → Prop :=
  LayoutOfPost rt S r (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d)

/-- **A stop that a run from the state `d` at directive 69 reaches inside the call of `layout_of`**, with `S`
bytes of stack for the callee. From `d` a run reaches `layout_of`'s entry, by the call in this stretch
(`LayoutCalled`), with the callee's precondition for the counts at `d`; from there it reaches the stop `st`, and the
call has not returned with its postcondition. The stop has a cause in `Lc`.
For `LayoutCause` this is `LayoutStopIn`. -/
def LayoutStopOf [Host] (Lc : LayoutEnds) (rt : Runtime) (S k : Nat) (d : MachineData) (st : MachineState) : Prop :=
  ∃ σ, StopsIn (Kraken.label! layoutOfLabel)
    (fun m ↦ LayoutOfFormatPre rt S σ (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2
      (proveLayoutOfLoc.rows d) m ∧ LayoutCalled k d m)
    (LayoutOfPost rt S σ (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d))
    ⟨d, Host.addrOf (k + 69)⟩ st ∧ Lc rt S ⟨d, Host.addrOf (k + 69)⟩ st

/-- **A stop that a run from the state `d` at directive 69 reaches inside the call of `layout_of`**, with `S`
bytes of stack for the callee. From `d` a run reaches `layout_of`'s entry, by the call in this stretch
(`LayoutCalled`), with the callee's precondition for the counts at `d`; from there it reaches the stop `st`, and the
call has not returned with its postcondition. The cause (`LayoutCause`): an allocation failed, or the stop is inside a
call of `tables` that a run from directive 69 reaches. It is not stated that this same call of `layout_of` makes that
call of `tables`. -/
def LayoutStopIn [Host] (rt : Runtime) (S k : Nat) (d : MachineData) (st : MachineState) : Prop :=
  ∃ σ, StopsIn (Kraken.label! layoutOfLabel)
    (fun m ↦ LayoutOfFormatPre rt S σ (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2
      (proveLayoutOfLoc.rows d) m ∧ LayoutCalled k d m)
    (LayoutOfPost rt S σ (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d))
    ⟨d, Host.addrOf (k + 69)⟩ st ∧ LayoutCause rt S ⟨d, Host.addrOf (k + 69)⟩ st

/-- **A stop at the entry of a failed allocation, inside the call of `layout_of`** (`LayoutStopOf`). The set has no
other label.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's
entry is not proved and not a premise here. -/
abbrev LayoutStopAlloc [Host] (rt : Runtime) (S k : Nat) (d : MachineData) (st : MachineState) : Prop :=
  LayoutStopOf AllocCause rt S k d st

/-- **The bytes of the caller in the stretch**, at `prove_execution`'s entry `mx`: the result's first 16 bytes, the
length of the program, and the execution's bytes from 24 to 248. -/
def cutObjs (mx : MachineData) : List (BitVec 64 × Nat) :=
  [(reg mx .rdi, 16), (ProverAsm.Statement.Commit.off (reg mx .rsi) 16, 8),
    (ProverAsm.Statement.Commit.off (reg mx .rdx) 24, 224)]

/-- The fixed bytes of the image `J`, held as in the memory `d`, the runtime at `σ`. -/
def imageHold [Kraken.Labels] (J : Image) (σ : RtState) (d : DataMem) : HoldSet :=
  ⟨InRegions J.fixed, [], d, σ.tls, σ.thr⟩

end

public section

variable {m : MachineData}

/-- A slot of the frame is in the frame. -/
theorem inFrag_slot {o n i : Nat} (h : o + n ≤ 2888) (hi : i < n) :
    Fragment.InFrag m 2888 (frameAt m o + BitVec.ofNat 64 i) := by
  have h1 := ProverAsm.Runtime.inRange_add (a := Fragment.fragBase m) (show o + i + 8 < 2888 + 8 by omega)
  rw [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at h1
  show InRange _ _ (rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact h1

variable [Host] {rt : Runtime} {S Sl k : Nat} {σ : RtState} {mx d : MachineData}

/-- **The set is held at 69**, for a call of the code after it with its own stack. -/
theorem heldAt_69 {H : HoldSet} {Sc : Nat} {a : ProverX64V3Clmul.Shim.ProveExec.RunMem} {B : BitVec 64 → Nat}
    (h : ProverX64V3Clmul.Shim.ProveExec.HeadPre rt Sc σ a B mx) (hH : HeldAt H (Sc + hF.P + 8) σ mx) {d : MachineData}
    (hA : At69 mx d) : HeldAt H (Sc + 8) σ d := by
  refine hH.inner (hH.toHeld.frame hA.same fun q hq hx ↦ hH.stack q hq
    (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in h.run hx))) fun q hq ↦ ?_
  refine hA.stack h rfl (Nat.le_refl _) ?_
  have hn := ProverX64V3Clmul.Shim.ProveExec.rsp_num h.run hA.rsp
  have hT := h.run.T
  have htop := h.run.top
  have hP : hF.P = 2936 := rfl
  have e1 := Fragment.sub_toNat (x := rspOf d) (n := Sc + 8) (by omega)
  have e2 := Fragment.sub_toNat (x := rspOf d) (n := 8) (by omega)
  unfold scratchRet at hq
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by omega)]
  omega

/-- **One call of `layout_of` at a runtime that holds both images**, for any stop set `Stp`, from the same call at `rt`
with the constants that the code reads, by steps of `tc`. -/
theorem layoutOf_held_by {tc : MachineState → (MachineState → Prop) → Prop} {H : HoldSet} {Stp : MachineState → Prop} {logBc logMem : Nat} {rows : Vector Nat 6}
    (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hpre : LayoutOfPre (rt.hold H) S σ logBc logMem rows m)
    (h : ∀ r, LayoutOfFormatPre rt S r logBc logMem rows m → Eventually tc (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LayoutOfPost rt S r logBc logMem rows m st.data) ∨ Stp st)
      ⟨m, Kraken.label! layoutOfLabel⟩) :
    Eventually tc (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      LayoutOfPost (rt.hold H) S σ logBc logMem rows m st.data) ∨ Stp st) ⟨m, Kraken.label! layoutOfLabel⟩ := by
  obtain ⟨hrt, h1, h2, h3, h4, ⟨h5, h5'⟩, h6⟩ := hpre
  obtain ⟨r, rfl, hrt, hF⟩ := hrt.unhold
  have hoff : ∀ a ∈ [(reg m .rdi, 208), (reg m .rcx, 48)], ∀ q, InRange a.1 a.2 q → ¬ H.F q := fun a ha q hq hf ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (h5 a ha).2.1 i hi (.inr hf)
  exact (h r ⟨⟨⟨hrt, h1, h2, h3, h4, ⟨fun a ha ↦ ⟨(h5 a ha).1, fun i hi hx ↦
    (h5 a ha).2.1 i hi (.inl hx), (h5 a ha).2.2⟩, h5'⟩, h6⟩, hI.read hF hoff⟩, hE.read hF hoff⟩).monoR fun _ hs ↦
      hs.imp_left fun ⟨a, b, hp⟩ ↦ ⟨a, b, layoutOfPost_hold hp hF (hoff _ List.mem_cons_self)⟩

/-- **One call of `layout_of` at a runtime that holds both images**, for any stop set `Stp`, from the same call at `rt`
with the constants that the code reads. -/
theorem layoutOf_held {H : HoldSet} {Stp : MachineState → Prop} {logBc logMem : Nat} {rows : Vector Nat 6}
    (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hpre : LayoutOfPre (rt.hold H) S σ logBc logMem rows m)
    (h : ∀ r, LayoutOfFormatPre rt S r logBc logMem rows m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LayoutOfPost rt S r logBc logMem rows m st.data) ∨ Stp st)
      ⟨m, Kraken.label! layoutOfLabel⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      LayoutOfPost (rt.hold H) S σ logBc logMem rows m st.data) ∨ Stp st) ⟨m, Kraken.label! layoutOfLabel⟩ :=
  layoutOf_held_by hI hE hpre h

/-- More causes. -/
theorem LayoutStopOf.mono {Lc Lc' : LayoutEnds} {st : MachineState}
    (hc : Lc rt S ⟨d, Host.addrOf (k + 69)⟩ st → Lc' rt S ⟨d, Host.addrOf (k + 69)⟩ st)
    (h : LayoutStopOf Lc rt S k d st) : LayoutStopOf Lc' rt S k d st :=
  let ⟨σ, h, hl⟩ := h
  ⟨σ, h, hc hl⟩

/-- The stop of `LayoutStopAlloc` is at the entry of a failed allocation. -/
theorem LayoutStopAlloc.alloc {st : MachineState} (h : LayoutStopAlloc rt S k d st) :
    ProverX64V3Clmul.Runtime.AllocAbort st :=
  let ⟨_, _, hc⟩ := h
  hc

/-- **A stop of `LayoutStopAlloc` is one for all causes that have a failed allocation's entry.** -/
theorem LayoutStopAlloc.to {Lc : LayoutEnds} (hLc : HasAlloc Lc) {st : MachineState}
    (h : LayoutStopAlloc rt S k d st) : LayoutStopOf Lc rt S k d st := LayoutStopOf.mono (hLc _ _ _ _) h

/-- **The narrow end gives the wide one.** -/
theorem LayoutStopAlloc.cause {st : MachineState} (h : LayoutStopAlloc rt S k d st) : LayoutStopIn rt S k d st :=
  h.to hasAlloc_cause

/-- **`layout_cut_to` for any step relation** `tr` with the stretch's two walks and its one call. -/
theorem layout_cut_leg {tc tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hW : WalksAt tr (Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code k Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.c0) (hW' : Walks tr ProverX64V3Clmul.Prove.CpuProveExecution.code k Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.cL)
    (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (k + 104)) Stp)
    (hSl : Sl ≤ S)
    (hlo : ∀ r, ReturnsBy tc Stp (Kraken.label! layoutOfLabel) (LayoutEntry rt Sl k d r) (LayoutBack rt Sl d r))
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually tr (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ Stp st)
      ⟨d, Host.addrOf (k + 69)⟩ := by

  have hstk : ∀ {q}, Fragment.InFrag d 2888 q → ¬ H.F q := fun hq hf ↦
    hH.stack _ hf (hA.stack hh rfl (Nat.zero_le _) (.inr hq))
  have hex : execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsi : reg d .rsi = reg mx .rsi := hA.args .rsi (by simp)
  refine layoutOfFrag_held_leg hp (by omega) hW hW' hcall (fun m' hm ↦ layoutOf_held_by hI hE hm.1 fun r hr ↦ hlo r m' ⟨hr, hm.2⟩) (fun h ↦ absurd hw h) hpre (heldAt_69 hh hH hA)
    (fun i hi ↦ hstk (inRange_offset hi)) fun r hr i hi hf ↦ ?_
  have hr' : r = (frameAt d 2432, 208) ∨ r = (frameAt d 480, 48) ∨ r = (reg d .r14, 16) ∨
      r = (Statement.Commit.off (reg d .rsi) 16, 8) ∨ r = (Statement.Commit.off (execAt d) 24, 224) := by
    simpa [proveLayoutOfLoc, execReads] using hr
  rcases hr' with rfl | rfl | rfl | rfl | rfl
  · exact hstk (inFrag_slot (o := 2432) (n := 208) (by decide) hi) hf
  · exact hstk (inFrag_slot (o := 480) (n := 48) (by decide) hi) hf
  · dsimp only at hi hf
    rw [hA.r14] at hf
    exact hobj (reg mx .rdi, 16) (by simp [cutObjs]) _ (inRange_offset hi) hf
  · dsimp only at hi hf
    rw [hsi] at hf
    exact hobj (Statement.Commit.off (reg mx .rsi) 16, 8) (by simp [cutObjs]) _ (inRange_offset hi) hf
  · dsimp only at hi hf
    rw [hex] at hf
    exact hobj (Statement.Commit.off (reg mx .rdx) 24, 224) (by simp [cutObjs]) _ (inRange_offset hi) hf

/-- **From directive 69 through `layout_of` to 118 or 112, for any set `Stp` of stops**, with the set `H` held. `hlo`: `layout_of`'s contract at the call of this stretch, with its stops in `Stp`. The other premises are those of
`layout_cut_of`. -/
theorem layout_cut_to {Stp : MachineState → Prop} {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hSl : Sl ≤ S)
    (hlo : ∀ r, ProverX64V3Clmul.DispKit.CallOrStop Stp (Kraken.label! layoutOfLabel) (LayoutEntry rt Sl k d r) (LayoutBack rt Sl d r))
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ Stp st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_leg hp (walks_exe hp) (walks_exe hp) callsIn_exe hSl hlo hw hh hA hpre hH hI hE hobj

/-- **From directive 69 through `layout_of` to 118 or 112**, with the set `H` held, or to a stop inside the call of
`layout_of` with a cause in `Lc` (`LayoutStopOf`).

- `hlo`: `layout_of`'s contract in this run, the one premise on the code of a callee;
- `hC`: each cause is at a stop entry;
- `hw`: the two lengths that the stretch reads are powers of two;
- `hh`, `hA`: the entry `mx` of `prove_execution` and the state `d` at 69;
- `hpre`: the stretch's precondition at 69 (`At69.layoutPre` gives it from the entry);
- `hH`, `hI`, `hF`, `hobj`: `H` is held at the entry, it has the image's bytes that `layout_of` reads, and no byte of
  `cutObjs`. -/
theorem layout_cut_of {Lc : LayoutEnds} {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hSl : Sl ≤ S)
        (hC : ∀ st, Lc rt Sl ⟨d, Host.addrOf (k + 69)⟩ st → AtStop st)
    (hlo : LayoutOfFormatTo (fun st ↦ Lc rt Sl ⟨d, Host.addrOf (k + 69)⟩ st ∨
      ¬ Runs Host.exe ⟨d, Host.addrOf (k + 69)⟩ st) rt Sl)
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ LayoutStopOf Lc rt Sl k d st)
      ⟨d, Host.addrOf (k + 69)⟩ := by
  refine (eventually_tied (G := LayoutStopOf Lc rt Sl k d) ((layout_cut_to
    (Stp := fun st ↦ LayoutStopOf Lc rt Sl k d st ∨ ¬ Runs Host.exe ⟨d, Host.addrOf (k + 69)⟩ st) hp hSl
    (fun r ↦ callOrStop_cause hC (fun m hm ↦ hlo r _ _ _ m hm.1) fun _ hs hc ↦ ⟨r, hs, hc⟩)
    hw hh hA hpre hH hI hE hobj).mono fun _ hs ↦ or_assoc.mpr hs)).mono fun _ hs ↦ or_assoc.mp hs

/-- **`layout_cut_of` with `LayoutOfRun`**: a stop has a `LayoutCause`. -/
theorem layout_cut {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hSl : Sl ≤ S) (hlo : LayoutOfRun rt Sl)
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ LayoutStopIn rt Sl k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_of (Lc := LayoutCause) hp hSl (fun _ ↦ LayoutCause.atStop) (hlo _) hw hh hA hpre hH hI hE hobj

/-- **`layout_cut_of` with `LayoutOfAllocSpec`**: a stop is at the entry of a failed allocation. -/
theorem layout_cut_alloc {H : HoldSet} {a : RunMem} {B : BitVec 64 → Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hSl : Sl ≤ S) (hlo : LayoutOfAllocSpec rt Sl)
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hH : HeldAt H (S + hF.P + 8) σ mx) (hI : HoldsImage layoutImage H) (hE : HoldsImage formatImage H)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ H.F q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragHeldOk H rt (S + 8) σ d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data) ∨ LayoutStopAlloc rt Sl k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_of (Lc := AllocCause) hp hSl (fun _ h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)
    (fun σ logBc logMem rows m hm ↦ (hlo σ logBc logMem rows m hm).mono fun _ hs ↦ hs.imp_right .inl) hw hh hA hpre hH
        hI hE hobj

/-- **The same stretch for a call that knows only the loaded image** (`ImageHere`): the image's fixed bytes are the held
set, so no premise and no end speaks of one. `J` is any image that lists the objects `layout_of` reads. -/
theorem layout_cut_image_of {Lc : LayoutEnds} {J : Image} {a : RunMem} {B : BitVec 64 → Nat} {tb : BitVec 64}
    {off : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hSl : Sl ≤ S)
        (hC : ∀ st, Lc rt Sl ⟨d, Host.addrOf (k + 69)⟩ st → AtStop st)
    (hlo : LayoutOfFormatTo (fun st ↦ Lc rt Sl ⟨d, Host.addrOf (k + 69)⟩ st ∨
      ¬ Runs Host.exe ⟨d, Host.addrOf (k + 69)⟩ st) rt Sl)
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hl : layoutImage.Sub J) (hf : formatImage.Sub J) (hI : ImageHere J (S + hF.P + 8) σ tb off mx)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions J tb) q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      LayoutStopOf Lc rt Sl k d st)
      ⟨d, Host.addrOf (k + 69)⟩ := by
  have byte : ∀ {q}, InRegions J.fixed q → InRegions (imageRegions J tb) q ∧
      (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet mx (S + hF.P + 8) q ∧
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun {q} ⟨r, hr, hq⟩ ↦
    ⟨⟨r, fixed_region hr, hq⟩, hI.byte (fixed_region hr) hq⟩
  have hH : HeldAt (imageHold J σ mx.dmem) (S + hF.P + 8) σ mx := {
    same := fun _ _ ↦ rfl
    mapped := fun q hq _ ↦ (byte hq).2.1
    hole := fun q hq hx ↦ absurd (byte hq).2.1 fun hs ↦ isNone_not_some (hI.hole q hx) hs
    own := fun q hq _ ↦ (byte hq).2.2.1
    vis := fun b hb _ i hi hq ↦ (byte hq).2.2.2.2.2 b hb (inRange_offset hi)
    hid := fun b hb ↦ absurd hb List.not_mem_nil
    disj := hh.run.pre.2.2.1.2.1
    threads := ⟨rfl, rfl⟩
    stack := fun q hq ↦ (byte hq).2.2.2.2.1
    got := fun l hl i hi hq ↦ (byte hq).2.2.2.1 l hl i hi (inRange_self (by decide)) }
  have holds : ∀ {I : Image}, I.Sub J → HoldsImage I (imageHold J σ mx.dmem) := fun {I} hs ↦ {
    link := hI.link.link.of_sub hs
    file := hI.file.of_sub hs
    held := fun r hr q hq ↦ by
      have hx : InRegions J.fixed q := ⟨r, hs.fixed hr, hq⟩
      exact ⟨hx, hole_isSome hI.hole (byte hx).2.1⟩ }
  refine (layout_cut_of hp hSl hC hlo hw hh hA hpre hH (holds hl) (holds hf)
    fun o ho q hq hf ↦ hobj o ho q hq (byte hf).1).mono fun st hs ↦ ?_
  rcases hs with ⟨hpc, σ1, hok, -⟩ | ⟨hpc, σ1, ⟨bs, he⟩, -⟩ | hs
  · exact .inl ⟨hpc, σ1, hok⟩
  · exact .inr (.inl ⟨hpc, σ1, bs, he⟩)
  · exact .inr (.inr hs)

/-- **`layout_cut_image_of` with `LayoutOfRun`**: a stop has a `LayoutCause`. -/
theorem layout_cut_image {J : Image} {a : RunMem} {B : BitVec 64 → Nat} {tb : BitVec 64} {off : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hSl : Sl ≤ S) (hlo : LayoutOfRun rt Sl)
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hl : layoutImage.Sub J) (hf : formatImage.Sub J) (hI : ImageHere J (S + hF.P + 8) σ tb off mx)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions J tb) q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      LayoutStopIn rt Sl k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_image_of (Lc := LayoutCause) hp hSl (fun _ ↦ LayoutCause.atStop) (hlo _) hw hh hA hpre hl hf hI hobj

/-- **`layout_cut_image_of` with `LayoutOfAllocSpec`**: a stop is at the entry of a failed allocation. -/
theorem layout_cut_image_alloc {J : Image} {a : RunMem} {B : BitVec 64 → Nat} {tb : BitVec 64} {off : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hSl : Sl ≤ S) (hlo : LayoutOfAllocSpec rt Sl)
    (hw : PowLens d)
    (hh : HeadPre rt S σ a B mx) (hA : At69 mx d) (hpre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d)
    (hl : layoutImage.Sub J) (hf : formatImage.Sub J) (hI : ImageHere J (S + hF.P + 8) σ tb off mx)
    (hobj : ∀ o ∈ cutObjs mx, ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions J tb) q) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d st.data) ∨
      LayoutStopAlloc rt Sl k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  layout_cut_image_of (Lc := AllocCause) hp hSl (fun _ h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)
    (fun σ logBc logMem rows m hm ↦ (hlo σ logBc logMem rows m hm).mono fun _ hs ↦ hs.imp_right .inl) hw hh hA hpre hl
        hf hI hobj

end

#guard_axioms layoutOf_held
#guard_axioms LayoutStopAlloc.cause
#guard_axioms layout_cut_to
#guard_axioms layout_cut
#guard_axioms layout_cut_alloc
#guard_axioms layout_cut_image
#guard_axioms layout_cut_image_alloc
#guard_axioms layout_cut_image_of
#guard_axioms layout_cut_of

end ProverAsm.Contract.Prove.EntryImage

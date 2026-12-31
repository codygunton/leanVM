module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.BareMerge
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvGless
public import ProverX64V3Clmul.Execute.WalkMem.CallHoleErr

/-!
# The merge's events in `segments::run` (x86-64): the callees on the `Mem`

`EvCallees`: the contracts of `Mem::grow`, `Mem::link`, `Mem::conflict` and `Mem::spread` that the events use, at the
callees' stack. `AtCall.grow`, `AtCall.link`, `AtCall.conflict`, `AtCall.spread`: each callee's run as `EvM.memCall`
takes it, the memory it leaves by the model's function. `ErrRes`: the `ExecError` a failed store leaves at `R + 1024`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (errBytes u32Arg WordE NewErrAt)

@[expose] public section

/-- **The callees of the events** on the `Mem`, and `TABLE` at the entry. -/
structure EvCallees [Host] (c : Ctx) : Prop where
  grow : MemGrowHoleSpec c.rt (c.S + walkFrame)
  link : MemLinkHoleSpec c.rt (c.S + walkFrame)
  conflict : MemConflictHoleSpec c.rt (c.S + walkFrame)
  spread : MemSpreadHoleSpec c.rt (c.S + walkFrame)
  table0 : DlogTableAt c.σ0 c.m0.dmem c.tb0

/-- **An error at `R + 1024`** (`Fault::Conflict`, tag `0`), which owns `eb`. -/
def ErrRes [Host] (c : Ctx) (d : DataMem) (eb : List Region) : Prop :=
  ∃ f pc, NewErrAt d (c.R + 1024#64) f pc eb ∧ ∀ i < 4, f i = some 0

/-- **What `Mem::spread` leaves**: the model's memory and `Ok`, or an error, the model's `spread` failing. -/
def SpreadRes [Host] (c : Ctx) (mo : Mem GPow) (k : Nat) (w : E) (mo' : Mem GPow) (eb : List Region) (d : DataMem) :
    Prop :=
  (mo.spread k w = .ok mo' ∧ eb = [] ∧ WordAt d (c.R + 1024#64) 8 (2 ^ 64 - 1)) ∨
    ((mo.spread k w).toOption = none ∧ ErrRes c d eb)

/-- **A callee's run** from the machine `m`: back at the return address, the `Mem` and the runtime by `CallBack`, its
result `ret`; or a stop, at a capacity overflow only where the merge fails and the program has names (`X`). -/
def CalleeRun [Host] (X : Prop) (c : Ctx) (σ : RtState) (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (rest : List Region)
    (W : BitVec 64 → Prop) (ret : Mem GPow → List Region → MachineData → Prop) (l : Label) (m : MachineData) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦
    (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ ∃ (mo' : Mem GPow) (eb : List Region),
      CallBack c σ hm x (gless mo') tb rest eb W m st'.data ∧ ret mo' eb st'.data) ∨ FailStop X st')
    ⟨m, Kraken.Labels.label! l⟩

end

public section

/-- A `u32` argument. -/
theorem u32Arg_of {m : MachineData} {r : Reg64} {k : Nat} (h : reg m r = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    u32Arg m r = k := by
  unfold u32Arg
  rw [h, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable [Host] {c : Ctx} {σ : RtState} {hm : MemHdrs} {mo : Mem GPow} {tb : Option GPowHdr} {rest : List Region}
  {m : MachineData} {X : Prop}

/-- **`Mem::grow(k)`**, `k` at or past `used`. -/
theorem AtCall.grow (C : EvCallees c) (hL : Layout c) (h : AtCall c σ hm (gless mo) tb rest m) {k : Nat}
    (hdi : reg m .rdi = c.ma) (hsi : reg m .rsi = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) (hu : mo.used ≤ k) :
    CalleeRun X c σ hm (gless mo) tb rest (fun _ ↦ False) (fun mo' eb _ ↦ mo' = mo.grow k ∧ eb = []) memGrowLabel m := by
  have hr : (reg m .rsi).toNat = k := by
    rw [hsi, BitVec.toNat_ofNat]
    omega
  refine (C.grow σ hm (gless mo) tb m (by beta_reduce; rw [hdi, hr]; exact ⟨h.pre hL, hk, hu⟩)).mono fun st' h' ↦
    h'.imp (fun ⟨h1, h2, hP, hh⟩ ↦ ⟨h1, h2, mo.grow k, [], ?_, rfl, rfl⟩) .inl
  rw [hdi, hr] at hP
  exact callBack_of_post hL h.sofar h.env h.rsp C.table0 h.rest hP hh

/-- **`Mem::link(a, b)`.** -/
theorem AtCall.link (C : EvCallees c) (hL : Layout c) (h : AtCall c σ hm (gless mo) tb rest m) {a b : Nat}
    (hdi : reg m .rdi = c.ma) (hsi : reg m .rsi = BitVec.ofNat 64 a) (hdx : reg m .rdx = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hlk : ∀ k, (mo.links k).length < 2 ^ 59) :
    CalleeRun X c σ hm (gless mo) tb rest (fun _ ↦ False) (fun mo' eb _ ↦ mo' = mo.link a b ∧ eb = [])
      memLinkLabel m := by
  refine (C.link σ hm (gless mo) tb m (by
    beta_reduce
    rw [hdi]
    exact ⟨h.pre hL, linkPoolsOk h.sofar h.env h.held h.rsp, hlk⟩)).mono fun st' h' ↦
    h'.imp (fun ⟨h1, h2, hP, hh⟩ ↦ ⟨h1, h2, mo.link a b, [], ?_, rfl, rfl⟩) .inl
  rw [hdi, u32Arg_of hsi ha, u32Arg_of hdx hb, gless_link] at hP
  exact callBack_of_post hL h.sofar h.env h.rsp C.table0 h.rest hP hh

/-- The `Mem`'s program is the plan's. -/
theorem bare_of {d : DataMem} (henv : RunEnv c σ tb d) (hb : ShortKit c.K) : Bare d c.ma := fun p hp ↦ by
  obtain ⟨ph, hsh, hpw⟩ := henv.shared
  obtain rfl : p = ph.program := BitVec.eq_of_toNat_eq (hp.2.symm.trans hpw.2)
  exact hb _ _ _ _ _ hsh

/-- **`Mem::conflict(k, w)`**, the word `w` at `R + o`. -/
theorem AtCall.conflict (C : EvCallees c) (hX : X) (hL : Layout c) (h : AtCall c σ hm (gless mo) tb rest m) {k o : Nat} {w : E}
    (hsi : reg m .rsi = c.ma) (hdi : reg m .rdi = c.R + 1024#64) (hcx : reg m .rcx = c.R + BitVec.ofNat 64 o)
    (hdx : reg m .rdx = BitVec.ofNat 64 k) (hk : k < mo.used) (hk2 : k < 2 ^ 32) (ho : o + 24 ≤ 1024)
    (hw : WordE m.dmem (c.R + BitVec.ofNat 64 o) w) :
    CalleeRun (X ∧ ¬ BareMerge c) c σ hm (gless mo) tb rest (InRange (c.R + 1024#64) errBytes)
      (fun mo' eb m' ↦ mo' = mo ∧ ErrRes c m'.dmem eb) memConflictLabel m := by
  refine (specOrAlloc_or (N := BareMerge c) (F := fun m ↦ ¬ Bare m.dmem (reg m .rsi)) (C.conflict σ hm (gless mo) tb w) (fun hb ↦ hb.2.1 σ hm (gless mo) tb w) m (by
    rw [hsi, u32Arg_of hdx hk2]
    exact ⟨h.pre hL, errArgs h.sofar h.env h.held h.empty h.rsp hdi hcx ho hw, hk⟩)).mono fun st' h' ↦
    h'.imp (fun ⟨h1, h2, ⟨eb, hP⟩, hh⟩ ↦ ?_) (·.imp fun h0 ↦ ⟨hX, fun hb ↦ h0 hb (by rw [hsi]; exact bare_of h.env hb.1)⟩)
  rw [hsi, hdi] at hP
  obtain ⟨hB, hm', f, pc, he, -, hf, -⟩ := callBack_of_err hL h.sofar h.env h.empty h.rsp C.table0 h.rest
    (fun _ ⟨_, _, he, _, _, hn, _⟩ ↦ ⟨newErr_length he, hn⟩) hP hh
  exact ⟨h1, h2, mo, eb, hB, rfl, f, pc, he, hf⟩

/-- **`Mem::spread(k, w)`**, the word `w` at `R + o`; where the model's fails, `X` holds. -/
theorem AtCall.spread (C : EvCallees c) (hL : Layout c) (h : AtCall c σ hm (gless mo) tb rest m) {k o : Nat} {w : E}
    (hX : (mo.spread k w).toOption = none → X)
    (hsi : reg m .rsi = c.ma) (hdi : reg m .rdi = c.R + 1024#64) (hcx : reg m .rcx = c.R + BitVec.ofNat 64 o)
    (hdx : reg m .rdx = BitVec.ofNat 64 k) (hk2 : k < 2 ^ 32) (ho : o + 24 ≤ 1024)
    (hw : WordE m.dmem (c.R + BitVec.ofNat 64 o) w) :
    CalleeRun (X ∧ ¬ BareMerge c) c σ hm (gless mo) tb rest (InRange (c.R + 1024#64) errBytes)
      (fun mo' eb m' ↦ SpreadRes c mo k w mo' eb m'.dmem) memSpreadLabel m := by
  refine (specOrFail_or (N := BareMerge c) (F := fun m ↦ ¬ Bare m.dmem (reg m .rsi)) (C.spread σ hm (gless mo) tb w) (fun hb ↦ hb.2.2 σ hm (gless mo) tb w) m (by
    rw [hsi]
    exact ⟨h.pre hL, errArgs h.sofar h.env h.held h.empty h.rsp hdi hcx ho hw⟩)).mono fun st' h' ↦
    h'.imp (fun ⟨h1, h2, hP, hh⟩ ↦ ?_) (·.imp fun h0 ↦ ?_)
  swap
  · beta_reduce at h0
    rw [u32Arg_of hdx hk2, gless_spread, hsi] at h0
    refine ⟨hX ?_, fun hb ↦ h0.2 hb (bare_of h.env hb.1)⟩
    replace h0 := h0.1
    cases hs : mo.spread k w with
    | ok y => rw [hs] at h0; cases h0
    | error e => rfl
  rw [hsi, hdi, u32Arg_of hdx hk2, gless_spread] at hP
  cases hs : mo.spread k w with
  | ok y =>
    rw [hs] at hP
    obtain ⟨hB, _, hr⟩ := callBack_of_err (x' := gless y) (eb := []) hL h.sofar h.env h.empty h.rsp C.table0 h.rest
      (fun _ _ ↦ ⟨Nat.zero_le _, fun _ hb ↦ absurd hb List.not_mem_nil⟩) hP hh
    exact ⟨h1, h2, y, [], hB, .inl ⟨hs, rfl, hr⟩⟩
  | error e =>
    rw [hs] at hP
    obtain ⟨x', eb, hg, hP⟩ := hP
    obtain ⟨hB, hm', f, pc, he, -, hf, -⟩ := callBack_of_err hL h.sofar h.env h.empty h.rsp C.table0 h.rest
      (fun _ ⟨_, _, he, _, _, hn⟩ ↦ ⟨newErr_length he, hn⟩) hP hh
    refine ⟨h1, h2, x', eb, ?_, .inr ⟨by rw [hs]; rfl, f, pc, he, hf⟩⟩
    rw [gless_of_g hg]
    exact hB

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

import ProverX64V3Clmul.Runtime.Threads.Site.Generic
import ProverX64V3Clmul.KeccakGkr.StepSums.Dispatch

/-!
# `step_sums`' dispatch, one thread's `drain`, in the relation with store buffers (threads, a second site)

The second real site (`Site/Generic.lean`), a job of another shape than `replicate`'s: `step_sums`' sums trampoline
(`KeccakGkr/StepSums`), whose claims call `memset` and `fold_group`. `fold_group`'s contract has no stop (each slot
inside `committed`), so its claims are proved as a confined walk for every stop set (`claimRun1`, `claimRun2`, a
`ClaimRunIn` at any `stop`), and the site, as every other, is stated for any `stop` weakened to a `Stp` that reads no
memory (`AbortStop`, or `DrainEnds`' `EndStop`).

- `sums_shape`: the job has the site's `Shape`: a claim writes its elements (`regionsW y.reg y.tasks`), bytes of the
  buffer, which is job bytes (`Bytes`) apart from what the claims read (`RdG`, `Inv.sep`); its effect is nothing
  outside them (`Layout.taskRegions`); the invariant needs only `Reads` (`JobEnv.congr`) and `Bytes` mapped;
- `sums_hyp1`: `drain`'s `Hyp` at `open`'s instance (`step_sums::<1>`), its claims from `claimRun1`;
- `sums_drain_safe1`: `drain_safe` there, with `Atomic`: `drain`'s run ends at its return or at a stop of `Stp`.

The library's places, `MemCalls` and `LibApart` (OPEN, for P.02's certificate) are premises.
-/

namespace ProverAsm.Threads.Site

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64 ProverAsm.Threads.DrainWalk
open ProverAsm.Runtime.DrainWalk (Geo)
open ProverX64V3Clmul.KeccakGkr.StepSums (Layout Bytes RdG)

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A claim's elements are bytes of the buffer. -/
theorem sums_buf {y : Layout} {cl : Claim} {q : BitVec 64} (h : regionsW y.reg y.tasks cl q) :
    InRange y.buf (24 * y.N) q := by
  obtain ⟨t, -, -, -, e, -, -, he, hp⟩ := h
  exact y.elReg_buf he hp

/-- **`step_sums`' job has the site's shape**, its `WORKER_ID` cell apart from the buffer. -/
theorem sums_shape (y : Layout) {T : Nat} {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cell + BitVec.ofNat 64 i)) :
    Shape T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) (RdG y)
      y.eff (regionsW y.reg y.tasks) where
  wJ _ _ _ _ _ h := .inr (sums_buf h)
  wR _ _ q hI _ h := hI.sep q (sums_buf h)
  out _ _ q hI _ h := (y.taskRegions hI.bufN hcell y.tasks).foldl_writes _ _ _ q fun h' ↦ h ((regionsW_iff _ q).mpr h')
  tr _ _ hI hag hm := ⟨hI.env.congr fun q hq ↦ hag q (.inl hq), hm, hI.bufN, hI.sep⟩

end

section
variable [Host] {x : MachineData} {y : Layout} {cell : BitVec 64} {S wk T : Nat} {F : BitVec 64 → Prop}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64} {k kc : Nat}
  {rt : Runtime} {stop Stp : MachineState → Prop}

/-- The cell is apart from the buffer, by the layout. -/
theorem sums_cell (hs : SiteLay x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S wk T F) :
    ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cell + BitVec.ofNat 64 i) :=
  fun i hi h ↦ (hs.cellJ _ (in_add hi (by decide))).1 (.inr h)

/-- **`drain`'s `Hyp` at `step_sums::<1>`'s site**, its claims from `claimRun1` (at any `stop`). -/
theorem sums_hyp1 (hoff : SeqOffLib.Claims lib rt S T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) cell (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y)
      (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64)
    (hroom : (ProverX64V3Clmul.KeccakGkr.StepSums.job y).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (ProverX64V3Clmul.KeccakGkr.StepSums.job y)) 8)
    (hsc : Apart (slotAt (ProverX64V3Clmul.KeccakGkr.StepSums.job y)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0)
    (hs : SiteLay x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q) :
    Hyp lib Call Spawn tb F k x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) T
      (relyR x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S)
      (relyC x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) (regionsW y.reg y.tasks) cell S wk)
      (siteW x (regionsW y.reg y.tasks) S wk) (siteRd x (RdG y) (regionsW y.reg y.tasks) S wk)
      (SiteJ (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) cell wk x S) stop
      (siteLg Call x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S) :=
  site_hyp (sums_shape y (sums_cell hs))
    hoff hC0 hA hlibM hsp hp hlib g hT hT4
    hroom ha hsc hx hal hs fFr fCtr

/-- **`drain` at `step_sums::<1>`'s site up to a moment, with `Atomic`** (`site_drain_safe`): thread `i` runs `drain`
at `M` (able to step once its buffer is empty), or reached `drain`'s return with `SiteJ` of its view, or a stop of
`Stp`, by `M`; its steps from `n` kept `F` and met `Atomic`'s clauses for the windows from
`n`. The premises on the others are `hkeep`, `hkeepC` and `hnr` (no other thread reads a claim's elements or thread
`i`'s stack, which the claims' `memset` writes). `LibApart` is an OPEN premise, for P.02's certificate. -/
theorem sums_drain_safe1 (hoff : SeqOffLib.Claims lib rt S T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) cell (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y)
      (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64)
    (hroom : (ProverX64V3Clmul.KeccakGkr.StepSums.job y).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (ProverX64V3Clmul.KeccakGkr.StepSums.job y)) 8)
    (hsc : Apart (slotAt (ProverX64V3Clmul.KeccakGkr.StepSums.job y)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0)
    (hs : SiteLay x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) (ProverX64V3Clmul.KeccakGkr.StepSums.job y) x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem (ProverX64V3Clmul.KeccakGkr.StepSums.job y).vtable vtableCall
      (ProverX64V3Clmul.KeccakGkr.StepSums.job y).entry)
    (hJ : SiteJ (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) cell wk x S x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (i n M : Nat) (hnM : n ≤ M)
    (hg : ∀ k, k ≤ M → siteLg Call x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S (r.s k).lib)
    (hkeep : Lift.KeepOn r i F (relyR x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S) n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      relyC x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) (regionsW y.reg y.tasks) cell S wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (siteW x (regionsW y.reg y.tasks) S wk v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) cell S) t
      ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeAt r i n (F := F) x (SiteJ (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) cell wk x S) Stp M :=
  drain_safe hsys hspL r i n (sums_hyp1 hoff hC0 hA hlibM hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr)
    hst hNM hf htop hjob hdf htn hta hsl hJ hnM hg hkeep hkeepC hnr t ht htb hr hat

end

end ProverAsm.Threads.Site

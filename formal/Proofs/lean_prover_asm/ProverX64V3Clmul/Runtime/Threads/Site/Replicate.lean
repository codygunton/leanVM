import ProverX64V3Clmul.Runtime.Threads.Site.Generic
import ProverX64V3Clmul.Ntt.Replicate.FnJob

/-!
# `replicate`'s dispatch, one thread's `drain`, in the relation with store buffers (threads, a site)

The first real site (`Site/Generic.lean`): a thread that runs `drain` on `replicate`'s job (`replJob`), whose claims
are proved as a confined walk (`repl_run`, a `ClaimRunIn`) that calls `memcpy`.

- `repl_shape`: the job has the site's `Shape`: a claim writes its tasks' regions, which are bytes of the window
  (`replJ`) apart from what the claims read (`replR`); its effect is nothing outside them (`taskRegions`); the
  invariant needs only `replR` and the window mapped (`ReplInv.of_mapped`);
- `repl_hyp`, `repl_drain_ends`, `repl_drain_safe`: `drain`'s `Hyp`, `drain_ends` and `drain_safe` (with `Atomic`)
  at this site.

The library's places, `MemCalls` and `LibApart` (OPEN, for P.02's certificate) are premises.
-/

namespace ProverAsm.Threads.Site

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64 ProverAsm.Threads.DrainWalk
open ProverX64V3Clmul.Ntt.ReplicateFn
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack)
open ProverAsm.Runtime.DrainWalk (Geo)

section
variable [Kraken.Labels] {env : BitVec 64} {c : Capture} {B : Nat → UInt8}

omit [Kraken.Labels] in
theorem win_J {q : BitVec 64} (h : InRange c.dst c.winBytes q) : replJ env c q := .inr (.inl h)

/-- **`replicate`'s job has the site's shape**, its `WORKER_ID` cell apart from the window. -/
theorem repl_shape {T : Nat} {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i)) :
    Shape T (replJob env c) (ReplInv env c B) (replJ env c) (replR env c) (regionsEff (task c B) (ntask c))
      (regionsW (taskReg c) (ntask c)) where
  wJ _ _ _ hI _ h := by
    obtain ⟨t, -, -, ht, hr⟩ := h
    exact win_J (taskReg_win ht hI.pos hI.winNw hr)
  wR _ _ _ hI _ h := by
    obtain ⟨t, -, -, ht, hr⟩ := h
    exact hI.apart ht hr
  out _ _ q hI _ h := (taskRegions B hI.pos hI.winNw hcell).foldl_writes _ _ _ q fun h' ↦ h ((regionsW_iff _ q).mpr h')
  tr _ _ hI hag hm := hI.of_mapped hag hm

end

section
variable [Host] {x : MachineData} {env : BitVec 64} {c : Capture} {B : Nat → UInt8} {cell : BitVec 64}
  {wk T : Nat} {F : BitVec 64 → Prop} {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64} {k kr : Nat}
  {rt : Runtime} {Smc : Nat} {stop Stp : MachineState → Prop}

/-- The cell is apart from the window, by the layout. -/
theorem repl_cell (hs : SiteLay x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) wk T F) :
    ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i) :=
  fun i hi h ↦ (hs.cellJ _ (in_add hi (by decide))).1 (win_J h)

/-- **`drain`'s `Hyp` at `replicate`'s site.** -/
theorem repl_hyp (hoff : SeqOffLib.Claims lib rt (replStack Smc) T (replJob env c) cell (ReplInv env c B) (replJ env c)
      (regionsEff (task c B) (ntask c)) (regionsW (taskReg c) (ntask c)) (fun _ ↦ replR env c) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (replJob env c)) 8) (hsc : Apart (slotAt (replJob env c)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0)
    (hs : SiteLay x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q) :
    Hyp lib Call Spawn tb F k x (replJob env c) T (relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc))
      (relyC x (replJob env c) (replJ env c) (replR env c) (regionsW (taskReg c) (ntask c)) cell (replStack Smc) wk)
      (siteW x (regionsW (taskReg c) (ntask c)) (replStack Smc) wk)
      (siteRd x (replR env c) (regionsW (taskReg c) (ntask c)) (replStack Smc) wk)
      (SiteJ (ReplInv env c B) (replJ env c) cell wk x (replStack Smc)) stop
      (siteLg Call x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc)) :=
  site_hyp (repl_shape (repl_cell hs)) hoff hC0 hA hlibM hsp hp
    hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr

/-- **`drain` at `replicate`'s site in a fair run** (`site_drain_ends`). `LibApart` is an OPEN premise, for P.02's
certificate. -/
theorem repl_drain_ends (hoff : SeqOffLib.Claims lib rt (replStack Smc) T (replJob env c) cell (ReplInv env c B) (replJ env c)
      (regionsEff (task c B) (ntask c)) (regionsW (taskReg c) (ntask c)) (fun _ ↦ replR env c) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (replJob env c)) 8) (hsc : Apart (slotAt (replJob env c)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0)
    (hs : SiteLay x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) (replJob env c) x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem (replJob env c).vtable vtableCall (replJob env c).entry)
    (hJ : SiteJ (ReplInv env c B) (replJ env c) cell wk x (replStack Smc) x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hg : ∀ k, siteLg Call x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) (r.s k).lib) (hfair : r.Fair) (i n : Nat)
    (hkeep : ∀ m, n ≤ m → ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) ((r.s m).view (arch lib Call Spawn) i)
        ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → ¬ Lift.IS r i m →
      Lift.Quiet r i F n m →
      relyC x (replJob env c) (replJ env c) (replR env c) (regionsW (taskReg c) (ntask c)) cell (replStack Smc) wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc)) t
      ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    ∃ n', n ≤ n' ∧ Lift.Quiet r i F n n' ∧ ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      EndsAt x (SiteJ (ReplInv env c B) (replJ env c) cell wk x (replStack Smc)) Stp t'
        ((r.s n').view (arch lib Call Spawn) i) :=
  site_drain_ends (repl_shape (repl_cell hs)) hoff hC0 hA hlibM
    hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr hst hNM hf htop hjob hdf htn hta hsl hJ hsys hspL r hg hfair i n
    hkeep hkeepC t ht htb hr hat

/-- **`drain` at `replicate`'s site up to a moment, with `Atomic`** (`site_drain_safe`): the premises on the others
are `hkeep`, `hkeepC` and `hnr` (no other thread reads a claim's tasks' regions or thread `i`'s stack, which the
claims' `memcpy` writes). `LibApart` is an OPEN premise, for P.02's certificate. -/
theorem repl_drain_safe (hoff : SeqOffLib.Claims lib rt (replStack Smc) T (replJob env c) cell (ReplInv env c B) (replJ env c)
      (regionsEff (task c B) (ntask c)) (regionsW (taskReg c) (ntask c)) (fun _ ↦ replR env c) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (replJob env c)) 8) (hsc : Apart (slotAt (replJob env c)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0)
    (hs : SiteLay x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) wk T F)
    (fFr : ∀ q, F q → ¬ InRange (frame x) 88 q) (fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q)
    (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) (replJob env c) x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem (replJob env c).vtable vtableCall (replJob env c).entry)
    (hJ : SiteJ (ReplInv env c B) (replJ env c) cell wk x (replStack Smc) x.dmem)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (i n M : Nat) (hnM : n ≤ M)
    (hg : ∀ k, k ≤ M → siteLg Call x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) (r.s k).lib)
    (hkeep : Lift.KeepOn r i F (relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc)) n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      relyC x (replJob env c) (replJ env c) (replR env c) (regionsW (taskReg c) (ntask c)) cell (replStack Smc) wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (siteW x (regionsW (taskReg c) (ntask c)) (replStack Smc) wk v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At (relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc)) t
      ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeAt r i n (F := F) x (SiteJ (ReplInv env c B) (replJ env c) cell wk x (replStack Smc)) Stp M :=
  site_drain_safe (repl_shape (repl_cell hs)) hoff hC0 hA hlibM
    hsp hp hlib g hT hT4 hroom ha hsc hx hal hs fFr fCtr hst hNM hf htop hjob hdf htn hta hsl hJ hsys hspL r i n M hnM hg
    hkeep hkeepC hnr t ht htb hr hat

end

end ProverAsm.Threads.Site

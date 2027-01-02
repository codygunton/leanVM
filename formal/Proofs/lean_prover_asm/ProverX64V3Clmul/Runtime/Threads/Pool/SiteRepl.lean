import ProverX64V3Clmul.Runtime.Threads.Pool.WFoot
import ProverX64V3Clmul.Runtime.Threads.Site.Replicate

/-!
# A worker's `drain` at `replicate`'s site, for the pool (threads, step 2)

`WorkerHyp.drain` (`Pool/Position.lean`) asks, from each entry of `drain` by worker `i` from its loop, joined there,
that `drain` is safe up to every moment `M` up to which the pool's invariant holds. At `replicate`'s site that is
`repl_drain_safe` with `F` the two words (`WordByte p`, apart from `drain`'s frame and the counter: `words_not_frame`,
`words_not_ctr`), the thread standing at `drain`'s entry within `relyR` (reflexive), and `hkeep` from
`worker_keepOn`: up to `M` the worker stays joined while its steps are quiet on the words, so by the invariant no
site's wait ends, and what is left of the rely is the site's guarantee for thread 0 while its wait has not ended
(`hsite`) and the other workers' (`hoth`).

`repl_worker_drain`: that, from one entry. The premises on the others that stay are the rely of the other threads
(`hsite`, `hoth`, `hkeepC`) and `hnr`: they are about the other threads' `drain`s on the same job, whose steps keep
everything but the job's bytes, their own stacks and the counter (`site_drain_keep`); their discharge is an induction
over time over all the dispatch's threads at once, as `PoolAt`'s.

That induction is `site_feet` (`Pool/SiteFeet.lean`), at this site with `repl_shape` and `repl_run` for each
thread's `WORKER_ID` cell. `repl_room`: its layout premise `tasks + 4096 (T + 2) ≤ 2^64` holds at this site (`T` the
dispatch's drains), the tasks (`chunks · replicas`) at most the window's words, below `2^61`, for `T ≤ 2^48`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64 ProverAsm.Threads.DrainWalk ProverAsm.Threads.Site
open ProverX64V3Clmul.Ntt.ReplicateFn
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack)
open ProverAsm.Runtime.DrainWalk (Geo)

section
variable [Host] {x : MachineData} {env : BitVec 64} {c : Capture} {B : Nat → UInt8} {cell : BitVec 64}
  {wk T : Nat} {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64} {k kr kw : Nat}
  {rt : Runtime} {Smc : Nat} {stop : MachineState → Prop}

/-- **A worker's `drain` at `replicate`'s site, from one entry, up to `M`**: the clause of `WorkerHyp.drain`, from
`repl_drain_safe`, with `hkeep` from `worker_keepOn`. -/
theorem repl_worker_drain (hoff : ∀ cl, (∀ i < 8, ¬ InRange c.dst c.winBytes (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt (replStack Smc) T (replJob env c) cl (ReplInv env c B) (replJ env c)
        (regionsEff (task c B) (ntask c)) (regionsW (taskReg c) (ntask c)) (fun _ ↦ replR env c) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (g : Geo x) (hT0 : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 ≤ 2 ^ 64)
    (ha : Apart (frame x) 88 (slotAt (replJob env c)) 8) (hsc : Apart (slotAt (replJob env c)) 8 (ctrAt x) 8)
    (hx : Mapped x.dmem (rspOf x) 8) (hal : (ctrAt x).toNat % 8 = 0) {p sp : BitVec 64}
    (hs : SiteLay x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) wk T (WordByte p))
    (hst : ∀ s, stop s → AtStop s) (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) (replJob env c) x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem (replJob env c).vtable vtableCall (replJob env c).entry)
    (hJ : SiteJ (ReplInv env c B) (replJ env c) cell wk x (replStack Smc) x.dmem)
    (hmc : Mapped x.dmem (ctrAt x) 8)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) {i n : Nat} (hi : 1 ≤ i) (hTi : i < T) {t : Thr MachineState}
    (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    {M : Nat} (hlw : WordsOff r p i M) (hd : AtDrain kw sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)))
    (hxd : (view t.st ((r.s n).view (arch lib Call Spawn) i)).data = x) (hjn : JoinedH r p i n)
    (hnM : n ≤ M)
    (hg : ∀ k, k ≤ M → siteLg Call x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) (r.s k).lib)
    (hpool : ∀ m, m < M → PoolAt r p T m)
    (hsite : ∀ m, n ≤ m → m < M → ¬ Lift.IS r i m → r.who m = 0 →
      (wordsAt (r.s m).mem p).exited ≠ joins (wordsAt (r.s m).mem p).entry →
      relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc)
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hoth : ∀ m, n ≤ m → m < M → ¬ Lift.IS r i m → r.who m ≠ 0 →
      relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc)
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i (WordByte p) n m →
      relyC x (replJob env c) (replJ env c) (replR env c) (regionsW (taskReg c) (ntask c)) cell (replStack Smc) wk v w
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i (WordByte p) (siteW x (regionsW (taskReg c) (ntask c)) (replStack Smc) wk v w) n (m₀ + 1) M) :
    ∃ J, DrainWalk.SafeAt r i n (F := WordByte p) (view t.st ((r.s n).view (arch lib Call Spawn) i)).data J AtStop M := by
  have hrdi : reg x .rdi = p := hxd ▸ hd.2.2.2.1
  have hV : (r.s n).view (arch lib Call Spawn) i = x.dmem := by rw [← hxd]; rfl
  have hat : Lift.At (relyR x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc)) t
      ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩ := by
    refine ⟨?_, ?_⟩
    · rw [← hxd]
      have hpc : t.st.pc = Kraken.label! drainLabel := hd.1
      show (⟨_, t.st.pc⟩ : MachineState) = ⟨_, _⟩
      rw [hpc]; rfl
    · rw [hV]
      exact ⟨fun _ _ ↦ rfl, hmc, Nat.le_refl _, fun _ _ ↦ id⟩
  rw [hxd]
  exact ⟨_, repl_drain_safe (hoff cell (repl_cell hs)) hC0 hA hlibM hsp hp hlib g hT0 hT4 hroom ha hsc hx hal hs
    (fun _ hq ↦ words_not_frame g (by rw [hrdi]; exact hq)) (fun _ hq ↦ words_not_ctr g (by rw [hrdi]; exact hq))
    hst DrainWalk.noMem_atStop hf htop hjob hdf htn hta hsl hJ hsys hspL r i n M hnM hg
    (worker_keepOn hi hTi hpool hlw hjn hsite hoth) hkeepC hnr t ht htb hr hat⟩

omit [Host] in
/-- **The counter's room at `replicate`'s site**: its tasks, `chunks · replicas`, are at most the window's words
(`chunks ≤ msg_len`), and the window does not wrap, so they are below `2^61`; with at most `2^48` drains (`T`) the
counter has room for `T + 2` batches past them. -/
theorem repl_room [Kraken.Labels] (hw : NoWrap c.dst c.winBytes) (hT : T ≤ 2 ^ 48) :
    (replJob env c).tasks + 4096 * (T + 2) ≤ 2 ^ 64 := by
  have hch : c.chunks ≤ c.msgLen := by
    have h := Nat.div_mul_le_self (c.msgLen + 16384 - 1) 16384
    change c.chunks * 16384 ≤ _ at h
    omega
  have hnt : ntask c ≤ c.replicas * c.msgLen := by
    show c.chunks * c.replicas ≤ _
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hch
  have hwb : c.winBytes = 8 * (c.replicas * c.msgLen) := rfl
  unfold NoWrap at hw
  show ntask c + 4096 * (T + 2) ≤ 2 ^ 64
  omega

end

end ProverAsm.Threads.Pool

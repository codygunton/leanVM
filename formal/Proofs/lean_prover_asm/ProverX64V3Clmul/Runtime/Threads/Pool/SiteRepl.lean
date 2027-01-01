import ProverX64V3Clmul.Runtime.Threads.Pool.SiteC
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

`repl_worker_drain_disp`: that induction, `site_dispatch` at this site (`repl_shape`, `repl_run` for each thread's
`WORKER_ID` cell): `WorkerHyp.drain`'s clause for a worker of a dispatch window, by `drain_of_window`, the
others' relies discharged, `hC` assembled by `site_hC` (thread 0 out of its phase `h0C`, each worker `hW`, which
`workers_hC` gives from where the worker stands). `repl_room`: the layout premise `tasks + 4096 (T + 2) ≤ 2^64` holds at this site, the
tasks (`chunks · replicas`) at most the window's words, below `2^61`, for `T ≤ 2^48` threads.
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
    (r : Run (arch lib Call Spawn)) (hg : ∀ k, siteLg Call x (replJob env c) (replJ env c) (replR env c) cell (replStack Smc) (r.s k).lib) {i n : Nat} (hi : 1 ≤ i) (hTi : i < T) {t : Thr MachineState}
    (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hlw : WordsOff r p i) (hd : AtDrain kw sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)))
    (hxd : (view t.st ((r.s n).view (arch lib Call Spawn) i)).data = x) (hjn : JoinedH r p i n) {M : Nat}
    (hnM : n ≤ M) (hpool : ∀ m, m < M → PoolAt r p T m)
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
    hst DrainWalk.noMem_atStop hf htop hjob hdf htn hta hsl hJ hsys hspL r hg i n M hnM
    (worker_keepOn hi hTi hpool hlw hjn hsite hoth) hkeepC hnr t ht htb hr hat⟩

omit [Host] in
/-- **The counter's room at `replicate`'s site**: its tasks, `chunks · replicas`, are at most the window's words
(`chunks ≤ msg_len`), and the window does not wrap, so they are below `2^61`; with at most `2^48` threads the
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

/-- **A worker's `drain` at `replicate`'s site, from its dispatch window**: `WorkerHyp.drain`'s clause for worker `i`
entering `drain` at `n i` with `Xs i`, joined there, its `F` the pool's two words, a thread of the dispatch `D`
(`site_dispatch`, whose premises are the window's, with `repl_shape` and `repl_run` for each thread). The window ends
at `b`, where the site's wait has ended with the pool's invariant (`exited` the entry word's joins), so `drain` has
ended before (`ended_before`). -/
theorem repl_worker_drain_disp (hoff : ∀ cl, (∀ i < 8, ¬ InRange c.dst c.winBytes (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt (replStack Smc) T (replJob env c) cl (ReplInv env c B) (replJ env c)
        (regionsEff (task c B) (ntask c)) (regionsW (taskReg c) (ntask c)) (fun _ ↦ replR env c) stop)
    (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (hT0 : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : (replJob env c).tasks + 4096 * (T + 2) ≤ 2 ^ 64)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hst : ∀ s, stop s → AtStop s)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {Xs : Nat → MachineData} {cells : Nat → BitVec 64} {wks : Nat → Nat}
    {ctr : BitVec 64}
    (hl : DispLay Xs (replJob env c) (replJ env c) (replR env c) (regionsW (taskReg c) (ntask c)) cells
      (replStack Smc) ctr)
    {a b : Nat} (hc0 : wordOf (r.s a).mem ctr 8 ≤ (replJob env c).tasks) (hm0 : Mapped (r.s a).mem ctr 8)
    (hJs : ∀ m, a < m → m ≤ b → SomeOn r (replJ env c) m)
    {D : Nat → Prop} {n : Nat → Nat} {F Bf : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hDT : ∀ j, D j → j < T)
    (E : ∀ j, D j → SiteEntry r j (n j) (Xs j) (replJob env c) (ReplInv env c B) (replJ env c) (replR env c)
      (cells j) (replStack Smc) (wks j) T (F j))
    {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    (hok : ∀ k, Call.ok (r.s k).lib) (hTh : OwnApart Call Th)
    (hlive : ∀ k q, DispB D Xs (replJob env c) (replJ env c) (replR env c) (regionsW (taskReg c) (ntask c)) cells
      (replStack Smc) ctr q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hbuf : ∀ j, D j → BufIn r j (n j) (Bf j)) (ha : ∀ j, D j → a ≤ n j)
    (hrunK : ∀ j m, KpD D n b j m → ∃ t, (r.s m).thr j = some t ∧ t.mode = .run)
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop}
    (hQ : ∀ j m, Q j m → ¬ InD r D n Xs AtStop b j m ∧ a ≤ m ∧ m < b)
    (hAq : ∀ j M, (∀ m, m < M → Q j m → ¬ Lift.IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m → FootAt r j' m'
        (WrS r (InD r D n Xs AtStop b) (KpD D n b) n Xs (regionsW (taskReg c) (ntask c)) (replStack Smc) wks Bf Wo j' m')
        (RdS r (InD r D n Xs AtStop b) n Xs (replJob env c) (replR env c) (regionsW (taskReg c) (ntask c)) (replStack Smc)
          wks Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧
          WrE r j (n j) (Xs j) (regionsW (taskReg c) (ntask c)) (replStack Smc) (wks j) (Bf j) m q)) (Ro j m))
    (hBq : ∀ i m, Q i m → ¬ Lift.IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m
        (WrS r (InD r D n Xs AtStop b) (KpD D n b) n Xs (regionsW (taskReg c) (ntask c)) (replStack Smc) wks Bf Wo
          (r.who m) m)
        (RdS r (InD r D n Xs AtStop b) n Xs (replJob env c) (replR env c) (regionsW (taskReg c) (ntask c)) (replStack Smc)
          wks Ro (r.who m) m)) →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (h0C : ∀ m, a ≤ m → m < b → ¬ InD r D n Xs AtStop b 0 m → ¬ Q 0 m →
      FootAt r 0 m (fun q ↦ Wo 0 m q ∨ (KpD D n b 0 m ∧
        WrE r 0 (n 0) (Xs 0) (regionsW (taskReg c) (ntask c)) (replStack Smc) (wks 0) (Bf 0) m q)) (Ro 0 m))
    (hW : ∀ j m, 1 ≤ j → a ≤ m → m < b → (∀ j' m', a ≤ m' → m' < m → FootAt r j' m'
        (WrS r (InD r D n Xs AtStop b) (KpD D n b) n Xs (regionsW (taskReg c) (ntask c)) (replStack Smc) wks Bf Wo j' m')
        (RdS r (InD r D n Xs AtStop b) n Xs (replJob env c) (replR env c) (regionsW (taskReg c) (ntask c)) (replStack Smc)
          wks Ro j' m')) → ¬ InD r D n Xs AtStop b j m →
      FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧
        WrE r j (n j) (Xs j) (regionsW (taskReg c) (ntask c)) (replStack Smc) (wks j) (Bf j) m q)) (Ro j m))
    (hCo : ∀ i j m, KpD D n b i m → ¬ InD r D n Xs AtStop b j m → j ≠ i →
      ∀ q, KC r i (n i) (Xs i) (replJob env c) (replR env c) (regionsW (taskReg c) (ntask c)) (cells i)
        (replStack Smc) (wks i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, KpD D n b i m → ¬ InD r D n Xs AtStop b j m → j ≠ i →
      ∀ q, SW r i (n i) (Xs i) (regionsW (taskReg c) (ntask c)) (replStack Smc) (wks i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, KpD D n b i m → KpD D n b j m → j ≠ i →
      ∀ q, KC r i (n i) (Xs i) (replJob env c) (replR env c) (regionsW (taskReg c) (ntask c)) (cells i)
        (replStack Smc) (wks i) m q → ¬ Bf j q)
    (hBc : ∀ j q, Bf j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → ¬ InD r D n Xs AtStop b j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    (h0 : BufsOk (r.s 0)) {i : Nat} (hDi : D i) {p : BitVec 64} (hFi : F i = WordByte p) (hi : 1 ≤ i)
    (hlw : WordsOff r p i) (hjn : JoinedH r p i (n i)) (hnb : n i ≤ b) (hpb : PoolAt r p T b)
    (hwb : (wordsAt (r.s b).mem p).exited = joins (wordsAt (r.s b).mem p).entry) {K : BitVec 64 → Prop}
    (hKf : ∀ q, K q → ¬ Own (Xs i) (replStack Smc) q ∧ ¬ InRange (frame (Xs i)) 88 q)
    (hKc : ∀ q, K q → ¬ InRange ctr 8 q) (hKw : ∀ cl q, K q → ¬ regionsW (taskReg c) (ntask c) cl q)
    (hKl : ∀ k q, K q → ¬ Call.own (r.s k).lib q) :
    (∀ M, n i ≤ M → (∀ n', n i ≤ n' → n' < M → ¬ Ended r i (Xs i) AtStop n') →
      ∃ J, DrainWalk.SafeAt r i (n i) (F := F i) (Xs i) J AtStop M) ∧
    ∀ m, n i ≤ m → (∀ n', n i ≤ n' → n' ≤ m → ¬ Ended r i (Xs i) AtStop n') → Lift.IS r i m → ∀ q, K q →
      ((r.s (m + 1)).view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q :=
  have hd := site_dispatch hC0 hA hlibM hsp hp hlib hT0 hT4 hroom htn hst DrainWalk.noMem_atStop hsys hspL hl hc0 hm0 hJs hDT
    (fun j hD ↦ repl_shape (repl_cell (E j hD).hs))
    (fun j hD ↦ hoff (cells j) (repl_cell (E j hD).hs)) E hAC hok hTh hlive hbuf ha
    hrunK hQ hAq hBq (site_hC h0C hW) hCo hCr hB0 hBc hCc h0
  have hend : ∃ n', n i ≤ n' ∧ n' < b ∧ Ended r i (Xs i) AtStop n' :=
    ended_before hlw hnb hjn (hFi ▸ hd.2.1 i b hDi hnb (Nat.le_refl _))
      (not_joined_of_wait hi (hDT i hDi) hpb hwb)
  ⟨fun M h1 h2 ↦ ⟨_, drain_of_window (fun M' h1' h2' ↦ hd.2.1 i M' hDi h1' h2') hend M h1 h2⟩,
    drainW_of_window (fun M' h1' h2' ↦ hd.2.1 i M' hDi h1' h2') hend
      (fun j q hq ↦ not_wrAt_of (hKf q hq).2 (by rw [hl.ctrX i]; exact hKc q hq)
        (fun _ _ h ↦ h.elim (hKw _ q hq) (hKf q hq).1) j) hKl⟩

end

end ProverAsm.Threads.Pool

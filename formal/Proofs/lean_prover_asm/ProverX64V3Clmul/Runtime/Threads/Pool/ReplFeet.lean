import ProverX64V3Clmul.Runtime.Threads.Pool.SiteFeet
import ProverX64V3Clmul.Runtime.Threads.Pool.SiteRepl

/-!
# The footprint table at `replicate`'s site (threads, step 2)

`repl_site_feet`: `site_feet` at `replicate`'s job (`replJob`, `ReplInv`, `replJ`, `replR`, the claims' regions and
`replStack`). Its three per-job premises are discharged here: each thread's `Shape` is `repl_shape` at its
`WORKER_ID` cell, apart from the window by the thread's layout (`repl_cell` of `SiteEntry.hs`); the claims' run is the
sequential proof `hoff` at that cell; the counter's room is `repl_room`, from the window not wrapping and at most `2^48`
threads. Every other premise is `site_feet`'s, at these pieces.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)
open ProverX64V3Clmul.Ntt.ReplicateFn
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The footprint table at `replicate`'s site** (`site_feet` at `replicate`'s job). The job's `Shape` at each
thread's cell is `repl_shape`, its claims' run `hoff` at that cell (the cell apart from the window by the thread's
`SiteLay`, `repl_cell`), the counter's room `repl_room` (`hw`, `hT48`). The conclusion is `site_feet`'s. -/
theorem repl_site_feet {r : Run (arch lib Call Spawn)} {k kD : Nat} {L : PoolLayout} {rt : Runtime} {a b : Nat}
    (hNS : NoStopBefore r L.T b)
    (hp : Placed Closure0Closure1Closure12.code k) (hlibP : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (hnw : NoWrap L.p poolBytes)
    -- `drain` and the library
    (hC0 : MemCalls rt.loose Call) (hLA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc) (hpD : Placed ParallelDrain.code kD)
    (hT0 : 0 < L.T) (hT4 : 4 * L.T < 2 ^ 64) (htn : NoWrap (addrOf topologyLabel) topoBytes)
    {stop : MachineState → Prop} (hst : ∀ s, stop s → AtStop s)
    -- `replicate`'s capture: its window does not wrap, at most `2^48` threads (the counter's room, `repl_room`)
    {env : BitVec 64} {cp : Capture} {Bv : Nat → UInt8} {Smc : Nat} (hw : NoWrap cp.dst cp.winBytes)
    (hT48 : L.T ≤ 2 ^ 48)
    -- the pool's pieces
    {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop} {St : Nat → Prop}
    -- the dispatch's threads
    {X : Nat → MachineData} {cell : Nat → BitVec 64} {wk : Nat → Nat} {ctr : BitVec 64}
    {D : Nat → Prop} {n : Nat → Nat} {F B : Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop}
    -- the footprints: out of `drain`, thread 0's `Wo0`/`Ro0`, a worker's reads `RoW`; the table's and the site's
    {Wo0 Ro0 : Nat → BitVec 64 → Prop} {RoW : Nat → Nat → BitVec 64 → Prop}
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop} {Rt : Nat → Nat → BitVec 64 → Prop}
    {R0 : Nat → BitVec 64 → Prop} {Ex : Nat → Nat → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (eDw : Dw = fun j m q ↦ (InD r D n X AtStop b j m ∧ WrD r j (n j) (X j) (regionsW (taskReg cp) (ntask cp))
        (replStack Smc) (wk j) (B j) m q) ∨
      (KpD D n b j m ∧ WrE r j (n j) (X j) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk j) (B j) m q))
    (eW0 : W0 = fun m q ↦ Wo0 m q ∨ Dw 0 m q)
    (eRt : Rt = fun j m q ↦
      (InD r D n X AtStop b j m ∧ RdAt r j (n j) (X j) (replJob env cp) (siteRd (X j) (replR env cp) (regionsW
          (taskReg cp) (ntask cp)) (replStack Smc) (wk j)) m q) ∨ RoW j m q)
    (eR0 : R0 = fun m q ↦
      (InD r D n X AtStop b 0 m ∧ RdAt r 0 (n 0) (X 0) (replJob env cp) (siteRd (X 0) (replR env cp) (regionsW
          (taskReg cp) (ntask cp)) (replStack Smc) (wk 0)) m q) ∨ Ro0 m q)
    (eEx : Ex = fun j m ↦ InD r D n X AtStop b j m →
      FootAt r j m (WrD r j (n j) (X j) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk j) (B j) m) (RdAt r j
          (n j) (X j) (replJob env cp) (siteRd (X j) (replR env cp) (regionsW (taskReg cp) (ntask cp)) (replStack
          Smc) (wk j)) m) ∧
        XOn r j (X j) (replJob env cp) (n j) (m + 1))
    (eWo : Wo = fun j m q ↦ (j = 0 ∧ Wo0 m q) ∨ (1 ≤ j ∧ j < L.T ∧ WorkerOwn L.p (sp0 j - 376#64) (Bo j) q))
    (eRo : Ro = fun j m q ↦ (j = 0 ∧ Ro0 m q) ∨ (1 ≤ j ∧ j < L.T ∧ RoW j m q))
    (h0 : BufsOk (r.s 0))
    (hnone : ∀ j m, L.T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = [])
    (hmapG : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 0) 8)
    (hmapE : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 256) 8)
    (hmapEm : ∀ m, Mapped (r.s m).mem (entryAt L.p) 8) (hmapXm : ∀ m, Mapped (r.s m).mem (exitedAt L.p) 8)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < L.T)
    (hT32 : L.T < 2 ^ 32) (hgen : GenSite r L.p) (h0P : PoolAt r L.p L.T 0)
    (hsite : ∀ m, (∀ m' ≤ m, PoolAt r L.p L.T m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r L.p L.T (m + 1))
    -- the workers at `L`
    (hPF0 : ∀ j, 1 ≤ j → j < L.T →
      ParkFeet Call k r L rt j (num j) 0 (sp0 j) (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0))
    (hPS0 : ∀ j, 1 ≤ j → j < L.T → ¬ St j →
      ¬ Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j → ParkStart0 k r L rt j (num j) (sp0 j))
    (hlw : ∀ j, 1 ≤ j → j < L.T → WordsOff r L.p j)
    (mapF : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (wframe (sp0 j - 376#64)) 80)
    (refused : ∀ j, 1 ≤ j → j < L.T → RefusedOff k r j (OffFs L.p (sp0 j - 376#64) (Bo j)))
    (hb0e : ∀ j, 1 ≤ j → j < L.T → (r.s 0).buf j = [])
    (hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, (r.s n₀).thr j = some t₀ →
      ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls j).1)
    (hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨sp0 j - 376#64, L.p,
      Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num j), 0#64⟩ rt (L.record j) L.wp
      (L.tls j).1 L.errnoOff q → Bo j q)
    (x0w : ∀ j, 1 ≤ j → j < L.T →
      Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j → XAtL r L j 0)
    (xF : ∀ j, 1 ≤ j → j < L.T →
      ∀ q, XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
        ¬ InRange (wframe (sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q)
    -- the starts
    (hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hS : ∀ j, St j → StartIn k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) (L.record j) j (OffFs L.p (sp0 j - 376#64) (Bo j))
      fun m ↦ StartRl (K j) (L.record j) (Kb j m))
    (hfK : ∀ j, St j → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q → K j q)
    -- the workers' reads out of `drain`: in a start, at a walked place, on a path not walked, at the exit
    (hRs : ∀ j m, St j → m < b → IS r j m → ∀ t, (r.s m).thr j = some t →
      ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → RoW j m q)
    (hRw : ∀ j m, 1 ≤ j → j < L.T → m < b → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q ∨
      InRange (L.p + BitVec.ofNat 64 0) 8 q ∨ InRange (L.p + BitVec.ofNat 64 256) 8 q → RoW j m q)
    (hrd : ∀ j m, 1 ≤ j → j < L.T → m < b →
      (∃ n₀, n₀ ≤ m ∧ OffFrom k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) (Bo j) j n₀ ∧ ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r j m') →
      IS r j m → ∀ t, (r.s m).thr j = some t →
        ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → RoW j m q)
    (hXR : ∀ j m, 1 ≤ j → j < L.T → m < b → ∀ q, InRange (exitedAt L.p) 8 q → RoW j m q)
    (hap0 : ∀ i m, St i → m < b → i ≠ 0 → ∀ q, StartK (K i) (L.record i) q ∨ Kb i m q → ¬ W0 m q)
    -- the layout (`PoolApart`), and thread 0's footprint and `drain`'s writes apart from what the workers keep
    {box : Nat → BitVec 64} (hPA : PoolApart L L.p (fun j ↦ sp0 j - 376#64) Bo K (fun j ↦ L.record j) box)
    (hKb : ∀ i m q, Kb i m q → InRange (box i) 24 q)
    (hDw : ∀ i j m, St i → m < b → j ≠ i → ∀ q, StartK (K i) (L.record i) q ∨ Kb i m q → ¬ Dw j m q)
    (h0S : ∀ i, 1 ≤ i → i < L.T → ∀ m q, m < b → InRange (L.stack i).1 (L.stack i).2 q → ¬ W0 m q)
    (h0A : ∀ m q, m < b → InRange (L.p + BitVec.ofNat 64 576) 8 q → ¬ W0 m q)
    (h0C : ∀ i, 1 ≤ i → i < L.T → ∀ m q, m < b → InRange (L.record i) 8 q → ¬ W0 m q)
    (h0U : ∀ i, 1 ≤ i → i < L.T → ∀ m q, m < b →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ W0 m q)
    (hDS : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i → InRange (L.stack i).1 (L.stack i).2 q → ¬ Dw j m q)
    (hDA : ∀ j m q, m < b → InRange (L.p + BitVec.ofNat 64 576) 8 q → ¬ Dw j m q)
    (hDC : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i → InRange (L.record i) 8 q → ¬ Dw j m q)
    (hDU : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ Dw j m q)
    (hlib : ∀ i m, St i → m < b → ∀ q, (StartK (K i) (L.record i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hD : ∀ i m, St i → DtorsOnce r i m) (hmap : ∀ i m, St i → DtorsMapped r i m)
    -- the site: the layout, the counter, the entries
    (hl : DispLay X (replJob env cp) (replJ env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp)) cell (replStack
        Smc) ctr) (hc0 : wordOf (r.s a).mem ctr 8 ≤ (replJob env cp).tasks)
    (hm0 : Mapped (r.s a).mem ctr 8) (hJs : ∀ m, a < m → m ≤ b → SomeOn r (replJ env cp) m)
    (hDT : ∀ j, D j → j < L.T)
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt (replStack Smc) L.T (replJob env cp) cl (ReplInv env cp Bv) (replJ env cp) (regionsEff
          (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp)) (fun _ ↦ (replR env cp)) stop)
    (E : ∀ j, D j → SiteEntry r j (n j) (X j) (replJob env cp) (ReplInv env cp Bv) (replJ env cp) (replR env cp)
        (cell j) (replStack Smc) (wk j) L.T (F j))
    {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    (hok : ∀ k, Call.ok (r.s k).lib) (hTh : OwnApart Call Th)
    (hlive : ∀ k q, DispB D X (replJob env cp) (replJ env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp)) cell
        (replStack Smc) ctr q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hbuf : ∀ j, D j → BufIn r j (n j) (B j)) (ha : ∀ j, D j → a ≤ n j)
    (hrunK : ∀ j m, KpD D n b j m → ∃ t, (r.s m).thr j = some t ∧ t.mode = .run)
    (hQ : ∀ j m, Q j m → ¬ InD r D n X AtStop b j m ∧ a ≤ m ∧ m < b)
    (hAq : ∀ j M, (∀ m, m < M → Q j m → ¬ IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D n X AtStop b) (KpD D n b) n X (regionsW (taskReg cp) (ntask cp)) (replStack
            Smc) wk B Wo j' m')
          (RdS r (InD r D n X AtStop b) n X (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp))
              (replStack Smc) wk Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧ WrE r j (n j) (X j) (regionsW (taskReg cp) (ntask cp))
            (replStack Smc) (wk j) (B j) m q)) (Ro j m))
    (hBq : ∀ i m, Q i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (WrS r (InD r D n X AtStop b) (KpD D n b) n X (regionsW (taskReg cp) (ntask
          cp)) (replStack Smc) wk B Wo (r.who m) m)
        (RdS r (InD r D n X AtStop b) n X (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp))
            (replStack Smc) wk Ro (r.who m) m)) →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hCo : ∀ i j m, KpD D n b i m → ¬ InD r D n X AtStop b j m → j ≠ i →
      ∀ q, KC r i (n i) (X i) (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp)) (cell i) (replStack
          Smc) (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, KpD D n b i m → ¬ InD r D n X AtStop b j m → j ≠ i →
      ∀ q, SW r i (n i) (X i) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, KpD D n b i m → KpD D n b j m → j ≠ i →
      ∀ q, KC r i (n i) (X i) (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp)) (cell i) (replStack
          Smc) (wk i) m q → ¬ B j q)
    (hBc : ∀ j q, B j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → ¬ InD r D n X AtStop b j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    -- a worker's entry of `drain` in the window; `exited` at its exit; thread 0 out of `drain` and `Q`
    (hent : ∀ j n' t, 1 ≤ j → j < L.T → n' < b → (r.s n').thr j = some t →
      AtDrain k (sp0 j - 376#64) L.p (view t.st ((r.s n').view (arch lib Call Spawn) j)) →
      D j ∧ n j = n' ∧ X j = (view t.st ((r.s n').view (arch lib Call Spawn) j)).data)
    (hmX : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (exitedAt L.p) 8)
    (h0o : ∀ m, m < b → ¬ InD r D n X AtStop b 0 m → ¬ Q 0 m →
      FootAt r 0 m (fun q ↦ Wo0 m q ∨ (KpD D n b 0 m ∧ WrE r 0 (n 0) (X 0) (regionsW (taskReg cp) (ntask cp))
          (replStack Smc) (wk 0) (B 0) m q)) (Ro0 m))
    -- a worker's `drain` keeps the pool's words (`F`) and its own (`WorkerWords`): entered at RSP `sp - 8`, its
    -- claims' stack in its stack, the counter and the claims' bytes off its words
    (hFw : ∀ j, 1 ≤ j → j < L.T → D j → F j = WordByte L.p)
    (hXsp : ∀ j, 1 ≤ j → j < L.T → D j → rspOf (X j) = (sp0 j - 376#64) - 8#64) (hS200 : (replStack Smc) + 200 < 2 ^
        64)
    (hOwnS : ∀ j, 1 ≤ j → j < L.T → D j → ∀ q, Own (X j) (replStack Smc) q → InRange (L.stack j).1 (L.stack j).2 q)
    (hcw : ∀ j, 1 ≤ j → j < L.T → ∀ q, InRange ctr 8 q → ¬ WorkerWords L j q)
    (hWw : ∀ j, 1 ≤ j → j < L.T → ∀ c q, (regionsW (taskReg cp) (ntask cp)) c q → ¬ WorkerWords L j q) :
    (∀ j m, FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m)
      (PoolRd (· < b) L.T Rt R0 j m) ∧ Ex j m) ∧
    CtrUp r ctr a b ∧
    (∀ j M, D j → n j ≤ M → M ≤ b →
      SafeRd r j (n j) (F := F j) (X j) (replJob env cp) (SiteJ (ReplInv env cp Bv) (replJ env cp) (cell j) (wk j) (X
          j) (replStack Smc)) AtStop (siteW (X j) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk j))
        (siteRd (X j) (replR env cp) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk j)) M) ∧
    ∀ i m, Q i m → ¬ IS r i m →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
  site_feet hNS hp hlibP hl201 hl205 hsys hsp hst0 hnw hC0 hLA hlibM hspM hpD hT0 hT4 htn hst (repl_room hw hT48)
    eDw eW0 eRt eR0 eEx eWo eRo h0 hnone hmapG hmapE hmapEm hmapXm hT hT32 hgen h0P hsite hPF0 hPS0 hlw mapF refused
    hb0e hpk hBo x0w xF hSt hthr hS hfK hRs hRw hrd hXR hap0 hPA hKb hDw h0S h0A h0C h0U hDS hDA hDC hDU hlib hD
    hmap hl hc0 hm0 hJs hDT (fun j hD ↦ repl_shape (repl_cell (E j hD).hs)) (fun j hD ↦ hoff _ (repl_cell (E j hD).hs))
    E hAC hok hTh hlive hbuf ha hrunK hQ hAq hBq hCo hCr hB0 hBc hCc hent hmX h0o hFw hXsp hS200 hOwnS hcw
    hWw

end

end ProverAsm.Threads.Pool

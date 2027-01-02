import ProverX64V3Clmul.Runtime.Threads.Pool.SiteFeet
import ProverX64V3Clmul.Runtime.Threads.Pool.SiteRepl

/-!
# The footprint table at `replicate`'s site (threads, step 2)

`repl_site_feet`: `site_feet` at `replicate`'s job (`replJob`, `ReplInv`, `replJ`, `replR`, the claims' regions and
`replStack`). Its per-job premises are discharged here: each thread's `Shape` is `repl_shape` at its
`WORKER_ID` cell, apart from the window by the thread's layout (`repl_cell` of `SiteEntry.hs`); the claims' run is the
sequential proof `hoff` at that cell; the counter's room is `repl_room`, from the window not wrapping and at most
`2^48` drains. Every other premise is `site_feet`'s, at these pieces.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)
open ProverX64V3Clmul.Ntt.ReplicateFn
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack)

/-- A locked instruction on `(%r14)`, the pool's base with no displacement: the generation at `replicate`'s site. -/
def lockGen : Directive → Bool
  | .instr (.regular _ _ (.lock _ a)) => decide (a = { base := some (.reg .r14), idx := none, disp := .int64 0 })
  | _ => false

/-- **`replicate`'s row for `OpenOnceGen`**: of its 433 directives the only locked one on the generation is the
opening's `lock incq (%r14)` at 96 (`openingTail`). The back edges into `[0, 96]` (284 to 82, 291 to 87) are the
retry paths of the lock at 76, before the opening. The walk from the opening (95) to `drain`'s call (108) goes
through the wake loop (238–259, back to 105), which has no locked instruction. This is a row on the code; that the
walk takes the instruction at 96 once is the site's `OpenOnceGen`. -/
theorem repl_lockGen : (List.range ProverX64V3Clmul.Ntt.SourceReplicate.code.length).filter
    (fun i ↦ lockGen (ProverX64V3Clmul.Ntt.SourceReplicate.code[i]?.getD (.label ""))) = [96] := by
  decide +kernel

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The footprint table at `replicate`'s site** (`site_feet` at `replicate`'s job). The job's `Shape` at each
thread's cell is `repl_shape`, its claims' run `hoff` at that cell (the cell apart from the window by the thread's
`SiteLay`, `repl_cell`), the counter's room `repl_room` (`hw`, for `2^48` drains). The conclusion is
`site_feet`'s. -/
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
    -- `replicate`'s capture: its window does not wrap (the counter's room for `2^48` drains, `repl_room`)
    {env : BitVec 64} {cp : Capture} {Bv : Nat → UInt8} {Smc : Nat} (hw : NoWrap cp.dst cp.winBytes)
    -- the pool's pieces
    {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop} {St : Nat → Prop}
    -- the dispatch's drains: drain `u` by thread `th u`, entered at `n u` with `X u`
    {X : Nat → MachineData} {cell : Nat → BitVec 64} {wk : Nat → Nat} {ctr : BitVec 64}
    {D : Nat → Prop} {th n : Nat → Nat} {F B : Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop}
    -- the footprints: out of `drain`, thread 0's `Wo0`/`Ro0`, a worker's reads `RoW`; the table's and the site's
    {Wo0 Ro0 : Nat → BitVec 64 → Prop} {RoW : Nat → Nat → BitVec 64 → Prop}
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop} {Rt : Nat → Nat → BitVec 64 → Prop}
    {R0 : Nat → BitVec 64 → Prop} {Ex : Nat → Nat → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (eDw : Dw = fun j m q ↦ ∃ u, th u = j ∧
      ((InD r D th n X AtStop b u m ∧ WrD r j (n u) (X u) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk u)
          (B u) m q) ∨
        (KpD D n b u m ∧ WrE r j (n u) (X u) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk u) (B u) m q)))
    (eW0 : W0 = fun m q ↦ Wo0 m q ∨ Dw 0 m q)
    (eRt : Rt = fun j m q ↦ (∃ u, th u = j ∧ InD r D th n X AtStop b u m ∧
      RdAt r j (n u) (X u) (replJob env cp) (siteRd (X u) (replR env cp) (regionsW (taskReg cp) (ntask cp))
          (replStack Smc) (wk u)) m q) ∨ RoW j m q)
    (eR0 : R0 = fun m q ↦ (∃ u, th u = 0 ∧ InD r D th n X AtStop b u m ∧
      RdAt r 0 (n u) (X u) (replJob env cp) (siteRd (X u) (replR env cp) (regionsW (taskReg cp) (ntask cp))
          (replStack Smc) (wk u)) m q) ∨ Ro0 m q)
    (eEx : Ex = fun j m ↦ ∀ u, th u = j → InD r D th n X AtStop b u m →
      FootAt r j m (WrD r j (n u) (X u) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk u) (B u) m) (RdAt r j
          (n u) (X u) (replJob env cp) (siteRd (X u) (replR env cp) (regionsW (taskReg cp) (ntask cp)) (replStack
          Smc) (wk u)) m) ∧
        XOn r j (X u) (replJob env cp) (n u) (m + 1))
    (eWo : Wo = fun j m q ↦ (j = 0 ∧ Wo0 m q) ∨ (1 ≤ j ∧ j < L.T ∧ WorkerOwn L.p (sp0 j - 376#64) (Bo j) q))
    (eRo : Ro = fun j m q ↦ (j = 0 ∧ Ro0 m q) ∨ (1 ≤ j ∧ j < L.T ∧ RoW j m q))
    (h0 : BufsOk (r.s 0))
    (hnone : ∀ j m, L.T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = [])
    (hmapG : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 0) 8)
    (hmapE : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 256) 8)
    (hmapEm : ∀ m, m ≤ b → Mapped (r.s m).mem (entryAt L.p) 8)
    (hmapXm : ∀ m, m ≤ b → Mapped (r.s m).mem (exitedAt L.p) 8)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < L.T)
    (hT32 : L.T < 2 ^ 32)
    {s e : Nat} (PS : PoolSetup r L Bo s) (hone : OpenOnceGen r L.p s e)
    (hb0g : ∀ M, (∀ m, m < M → Q 0 m → ¬ IS r 0 m →
        Rq 0 m ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X (regionsW (taskReg cp) (ntask cp))
            (replStack Smc) wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp))
              (replStack Smc) wk Ro j' m')) → s ≤ m → m < e →
        BufIn r 0 m (fun q ↦ ¬ GenByte L.p q))
    (h0Q : ∀ m, s ≤ m → m < b → IS r 0 m → Q 0 m ∨ ∃ u, th u = 0 ∧ InD r D th n X AtStop b u m)
    (hmem0 : ∀ m, a ≤ m → m < b → ¬ Q 0 m → (∀ u, th u = 0 → ¬ InD r D th n X AtStop b u m) →
      r.who m = 0 → Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → (r.s (m + 1)).mem = (r.s m).mem)
    (hW0g : ∀ m q, m < b → (m < s ∨ e ≤ m) → Wo0 m q → ¬ GenByte L.p q)
    (hsiteQ : ∀ M, (∀ m, m < M → Q 0 m → ¬ IS r 0 m →
        Rq 0 m ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X (regionsW (taskReg cp) (ntask cp))
            (replStack Smc) wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp))
              (replStack Smc) wk Ro j' m')) → Q 0 m → IS r 0 m →
        Keep0At r L.p L.T m)
    -- the workers at `L`
    (hPF0 : ∀ j, 1 ≤ j → j < L.T →
      ParkFeet Call k r L rt j (num j) 0 (sp0 j) (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0))
    (hPS0 : ∀ j, 1 ≤ j → j < L.T → ¬ St j →
      ¬ (Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j ∧ XAtL r L j 0) → ParkStart0 k r L rt j (num j) (sp0 j))
    (mapF : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (wframe (sp0 j - 376#64)) 80)
    (refused : ∀ j, 1 ≤ j → j < L.T → RefusedOff k r j (OffFs L.p (sp0 j - 376#64) (Bo j)) b)
    (hb0e : ∀ j, 1 ≤ j → j < L.T → BufIn r j 0 fun q ↦ ¬ OffFs L.p (sp0 j - 376#64) (Bo j) q)
    (hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, n₀ ≤ b → (r.s n₀).thr j = some t₀ →
      ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls j).1)
    (hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨sp0 j - 376#64, L.p,
      Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num j), 0#64⟩ rt (L.record j) L.wp
      (L.tls j).1 L.errnoOff q → Bo j q)
    (xF : ∀ j, 1 ≤ j → j < L.T →
      ∀ q, XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
        ¬ InRange (wframe (sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q)
    -- the starts
    (hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hS : ∀ j, St j → StartIn k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) (L.record j) j (OffFs L.p (sp0 j - 376#64) (Bo j))
      (fun m ↦ StartRl (K j) (L.record j) (Kb j m)) b)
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
    (hDP : ∀ q, (∃ u, D u ∧ (B u q ∨ Own (X u) (replStack Smc) q ∨ ∃ c, (regionsW (taskReg cp) (ntask cp)) c q)) →
      ¬ InRange L.p poolBytes q)
    (hDC : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i → InRange (L.record i) 8 q → ¬ Dw j m q)
    (hDU : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ Dw j m q)
    (hlib : ∀ i m, St i → m < b → ∀ q, (StartK (K i) (L.record i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hD : ∀ i m, St i → m < b → DtorsOnce r i m) (hmap : ∀ i m, St i → m < b → DtorsMapped r i (m + 1))
    -- the site: the layout, the counter, the entries
    (hl : DispLay th X (replJob env cp) (replJ env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp)) cell
        (replStack Smc) ctr) (hctr : ctr = L.p + 128#64)
    (hz0 : ∃ a₀ e, a = a₀ + 1 ∧ IsZ ctr e ∧ (r.s a).mem = Ent.apply (r.s a₀).mem e)
    (hJs : ∀ m, a < m → m ≤ b → SomeOn r (replJ env cp) m)
    (hDT : ∀ u, D u → th u < L.T)
    (hDs : ∀ u, D u → Drains k r L.p (fun j ↦ sp0 j - 376#64)
      (fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (fun j ↦ BitVec.ofNat 64 (3 * num j)) L.T (b + 1)
      u)
    (hnD : ∀ u, D u → n u = drN L.T (n 0) u)
    (hwin : OpenWindow r L.p a b) (hab : a ≤ b)
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt (replStack Smc) L.T (replJob env cp) cl (ReplInv env cp Bv) (replJ env cp) (regionsEff
          (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp)) (fun _ ↦ (replR env cp)) stop)
    (E : ∀ u, D u → SiteEntry r (th u) (n u) (X u) (replJob env cp) (ReplInv env cp Bv) (replJ env cp) (replR env cp)
        (cell u) (replStack Smc) (wk u) L.T (F u))
    {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    (hok : ∀ k, k ≤ b → Call.ok (r.s k).lib) (hTh : OwnApart Call Th)
    (hlive : ∀ k q, k ≤ b → DispB D X (replJob env cp) (replJ env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp))
        cell (replStack Smc) ctr q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hlivP : ∀ k q, k ≤ b → InRange L.p poolBytes q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hbuf : ∀ u, D u → BufIn r (th u) (n u) (B u)) (ha0 : a ≤ n 0)
    (hrunK : ∀ u m, KpD D n b u m → ∃ t, (r.s m).thr (th u) = some t ∧ t.mode = .run)
    (hQ : ∀ j m, Q j m → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) ∧ a ≤ m ∧ m < b)
    (hAq : ∀ j M, (∀ m, m < M → Q j m → ¬ IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X (regionsW (taskReg cp) (ntask cp))
            (replStack Smc) wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp))
              (replStack Smc) wk Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨
          ∃ u, th u = j ∧ KpD D n b u m ∧ WrE r j (n u) (X u) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk
              u) (B u) m q) (Ro j m))
    (hBq : ∀ i m, Q i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X (regionsW (taskReg cp)
          (ntask cp)) (replStack Smc) wk B Wo (r.who m) m)
        (RdS r (InD r D th n X AtStop b) th n X (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp))
            (replStack Smc) wk Ro (r.who m) m)) →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hCo : ∀ i j m, KpD D n b i m → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) → j ≠ th i →
      ∀ q, KC r (th i) (n i) (X i) (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp)) (cell i)
          (replStack Smc) (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, KpD D n b i m → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) → j ≠ th i →
      ∀ q, SW r (th i) (n i) (X i) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, KpD D n b i m → KpD D n b j m → th j ≠ th i →
      ∀ q, KC r (th i) (n i) (X i) (replJob env cp) (replR env cp) (regionsW (taskReg cp) (ntask cp)) (cell i)
          (replStack Smc) (wk i) m q → ¬ B j q)
    (hBc : ∀ u q, B u q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) → ∀ q, InRange ctr 8 q →
      ¬ Wo j m q)
    -- a worker's arrival at `drain`'s entry in the window is a drain of the dispatch; `exited` at its exit; thread 0
    -- out of `drain` and `Q`
    (hent : ∀ j n' t, 1 ≤ j → j < L.T → n' ≤ b → (r.s n').thr j = some t →
      AtDrain k (sp0 j - 376#64) L.p (view t.st ((r.s n').view (arch lib Call Spawn) j)) →
        FirstArr k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) j n' →
      ∃ u, D u ∧ th u = j ∧ n u = n' ∧ X u = (view t.st ((r.s n').view (arch lib Call Spawn) j)).data)
    (hmX : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (exitedAt L.p) 8)
    (h0o : ∀ m, m < b → (∀ u, th u = 0 → ¬ InD r D th n X AtStop b u m) → ¬ Q 0 m →
      FootAt r 0 m (fun q ↦ Wo0 m q ∨
        ∃ u, th u = 0 ∧ KpD D n b u m ∧ WrE r 0 (n u) (X u) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk u)
            (B u) m q) (Ro0 m))
    -- a worker's `drain` keeps the pool's words (`F`) and its own (`WorkerWords`): entered at RSP `sp - 8`, its
    -- claims' stack in its stack, the counter and the claims' bytes off its words
    (hFw : ∀ u, D u → 1 ≤ th u → th u < L.T → F u = WordByte L.p)
    (hXsp : ∀ u, D u → 1 ≤ th u → th u < L.T → rspOf (X u) = (sp0 (th u) - 376#64) - 8#64)
    (hS200 : (replStack Smc) + 200 < 2 ^ 64)
    (hOwnS : ∀ u, D u → 1 ≤ th u → th u < L.T → ∀ q, Own (X u) (replStack Smc) q →
      InRange (L.stack (th u)).1 (L.stack (th u)).2 q)
    (hcw : ∀ j, 1 ≤ j → j < L.T → ∀ q, InRange ctr 8 q → ¬ WorkerWords L j q)
    (hWw : ∀ j, 1 ≤ j → j < L.T → ∀ c q, (regionsW (taskReg cp) (ntask cp)) c q → ¬ WorkerWords L j q) :
    (∀ j m, FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m)
      (PoolRd (· < b) L.T Rt R0 j m) ∧ Ex j m) ∧
    CtrUp r ctr a b ∧
    (∀ u M, D u → n u ≤ M → M ≤ b →
      SafeRd r (th u) (n u) (F := F u) (X u) (replJob env cp) (SiteJ (ReplInv env cp Bv) (replJ env cp) (cell u) (wk
          u) (X u) (replStack Smc)) AtStop
        (siteW (X u) (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk u)) (siteRd (X u) (replR env cp)
            (regionsW (taskReg cp) (ntask cp)) (replStack Smc) (wk u)) M) ∧
    (∀ i m, Q i m → ¬ IS r i m →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) ∧
    (∀ m ≤ b, PoolAt r L.p L.T m) ∧
    (∀ j, 1 ≤ j → j < L.T →
      WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r L.p (sp0 j - 376#64)
        (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64)
        (Bo j) j b) ∧
    (∀ j, 1 ≤ j → j < L.T →
      ParkFeet Call k r L rt j (num j) b (sp0 j) (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0)) ∧
    ∀ j, 1 ≤ j → j < L.T →
      OffBuf k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) j (Bo j) L.T b :=
  site_feet hNS hp hlibP hl201 hl205 hsys hsp hst0 hnw hC0 hLA hlibM hspM hpD hT0 hT4 htn hst (repl_room hw le_rfl)
    eDw eW0 eRt eR0
    eEx eWo eRo h0 hnone hmapG hmapE hmapEm hmapXm hT hT32 PS hone hb0g h0Q hmem0 hW0g
    hsiteQ hPF0 hPS0 mapF refused
    hb0e hpk hBo xF hSt hthr hS hfK hRs hRw hrd hXR hap0 hPA hKb hDw h0S h0A h0C h0U hDS hDP hDC hDU hlib hD hmap hl
    hctr hz0 hJs
    hDT hDs hnD hwin hab (fun u hD ↦ repl_shape (repl_cell (E u hD).hs)) (fun u hD ↦ hoff _ (repl_cell (E u hD).hs))
    E hAC hok hTh
    hlive hlivP hbuf ha0 hrunK hQ hAq hBq hCo hCr hB0 hBc hCc hent hmX h0o hFw hXsp hS200 hOwnS hcw hWw

end

end ProverAsm.Threads.Pool

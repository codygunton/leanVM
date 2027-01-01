import ProverX64V3Clmul.Runtime.Threads.Pool.FeetL

/-!
# A site's dispatch inside the footprint table: one induction over time (threads, step 2)

The site's joint rely (`site_rely_at`: the dispatch's threads in `drain` keep one another's bytes) and the pool's
footprint table (`pool_feet_at`: every thread within its place's footprint) each need the other's conclusion below
the move: a worker out of `drain` is within its footprint by where it stands (`WPos`), which needs `drain`'s safety up
to the move (`DrainHyp`), which needs `drain`'s rely, which needs the others' footprints. Here they are one induction:
`pool_feet_at` at the site's pieces, within the horizon `m < b` (the window's end, the next opening).

- the table's `Dw` is what a thread of the dispatch writes in `drain` (`WrD`) or may still buffer of it (`WrE`);
  thread 0's `W0` is that or `Wo0` (its own writes out of `drain`); a worker's reads are `RdAt` in `drain`, `RoW`
  out of it, thread 0's `Ro0`;
- the fact carried beside the footprints (`Ex`) is `drain`'s own footprint and `lock xadd`s (`XOn`) for a thread in
  `drain`, so the table's footprints give the site's (`WrS`, `RdS` with `Wo`/`Ro` a worker's own footprint and
  thread 0's `Wo0`/`Ro0`), and from them the counter's bound (`ctrUp_feet`);
- the phases with their own rely are `drain` (`InD`: `entry_rd` and `rd_foot`; its rely by `site_rely_at`) and thread
  0's `Q` (`hAq`, `hBq`, `site0_q`'s);
- `DrainHyp` at each horizon `M` is `entry_rd` with the rely from the footprints below `M`, a worker's entry of
  `drain` in the window being its entry of the dispatch (`hent`); at its exit a worker is within `exited` and what
  `drain` left (`ret_foot`, from `Ex` at its last move in `drain`; `WPos.ret` remembers that `drain`: `RetFrom`).

- `WorkerWords`, `words_in`, `words_not_own`: the words a worker's `drain` keeps are its own, off its claims' stack;
- `site_feet`: the table at a site's window, with the counter's bound and each thread's `drain` safe;
- `site_apart`: its `hCo`, `hCr`, `hCc` from the layout, thread 0's as `site0_apart`, a worker's own footprint's.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A worker's own words**: its stack, its thread-local block, its `Thread`'s count. -/
def WorkerWords (L : PoolLayout) (j : Nat) (q : BitVec 64) : Prop :=
  InRange (L.stack j).1 (L.stack j).2 q ∨ InRange (L.tls j).1 (L.tls j).2 q ∨ InRange (L.record j) 8 q

/-- **The words a worker's `drain` keeps are its own**: the loop frame's two words lie in its stack (`StackIn` of
`ParkLayAt`), `CURRENT` in its thread-local block (`ParkFeet.hcT`), the count at its `Thread`. -/
theorem words_in {k : Nat} {r : Run (arch lib Call Spawn)} {L : PoolLayout} {rt : Runtime} {j num N : Nat}
    {sp0 : BitVec 64} {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt j num N sp0 Wf) {q : BitVec 64}
    (hq : FWordByte (sp0 - 376#64) q ∨
      XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q) :
    WorkerWords L j q := by
  rcases hq with hq | hq | hq
  · have Y := P.hY
    unfold ParkLayAt at Y
    have hs := Y.stack
    have hn := Y.nwS
    refine .inl ?_
    simp only [StackIn, NoWrap, InRange, wframe] at hs hn ⊢
    rcases hq with hq | hq <;> simp only [InRange] at hq <;> bv_omega
  · exact .inr (.inl (P.hcT q hq))
  · rw [BitVec.add_sub_cancel] at hq
    exact .inr (.inr hq)

/-- **The words a worker's `drain` keeps are off its claims' stack** (`Own`, below `drain`'s entry RSP `sp - 8`, in
the worker's stack: `hOwn`): the loop frame's words above that RSP, `CURRENT` and the count apart from the stack
(`ParkLayAt`'s `aCura`, `aCount`). -/
theorem words_not_own {x : MachineData} {S : Nat} {L : PoolLayout} {rt : Runtime} {j num : Nat}
    {sp0 : BitVec 64} (Y : ParkLayAt L rt j num sp0) (hx : rspOf x = (sp0 - 376#64) - 8#64) (hS : S + 200 < 2 ^ 64)
    (hOwn : ∀ q, Own x S q → InRange (L.stack j).1 (L.stack j).2 q) {q : BitVec 64}
    (hq : FWordByte (sp0 - 376#64) q ∨
      XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q) :
    ¬ Own x S q := by
  unfold ParkLayAt at Y
  intro ho
  rcases hq with hq | hq | hq
  · simp only [FWordByte, Own, InRange, frame, hx] at hq ho
    rcases hq with hq | hq <;> bv_omega
  · obtain ⟨hnw, hap, -⟩ := Y.aCura
    have hnS := Y.nwS
    have hs := hOwn q ho
    simp only [Apart, NoWrap, InRange] at hnw hap hnS hs hq
    bv_omega
  · rw [BitVec.add_sub_cancel] at hq
    obtain ⟨hnw, hap, -⟩ := Y.aCount
    have hnS := Y.nwS
    have hs := hOwn q ho
    simp only [Apart, NoWrap, InRange] at hnw hap hnS hs hq
    bv_omega

/-- **The footprint table at a site's window, as one induction with the site's** (`pool_feet_at` at the site's
pieces, within the horizon `m < b`, no worker at a stop entry before `b`: `hNS`). The pool's premises are
`pool_feet_at`'s; the site's are `site_rely_at`'s and `entry_rd`'s (the layout `hl`, the counter `hc0`, `hm0`,
`hroom`, the entries `E`, thread 0's phase `Q`, `hAq`, `hBq`, the apartness `hCo`, `hCr`, `hB0`, `hBc`, `hCc`, the
library `hAC` …), at `Wo`/`Ro` a worker's own footprint and reads (`WorkerOwn`, `RoW`) and thread 0's (`Wo0`, `Ro0`).
What a thread out of `drain` writes and reads comes from the table; left are:
- `hent`: a worker at `drain`'s entry in the window is a thread of the dispatch entering there, with its data;
- `hmX`, `hXR`: `exited` mapped on a worker's view and among its reads (at its exit it came back from the dispatch's
  `drain`, `RetFrom`, `hent`);
- `h0o`: thread 0, out of `drain` and `Q` before `b`, within `Wo0` and what its `drain` left, reading `Ro0`;
- `hFw`, `hXsp`, `hS200`, `hOwnS`, `hcw`, `hWw`: a worker's `drain` keeps the pool's words (`F`), its loop frame's
  words, `CURRENT` and the count (`FWordByte`, `XB`: its own words, `words_in`, off its claims' stack,
  `words_not_own`, off the counter and the claims' bytes; the library's never, by `ParkFeet`).
The table's pieces are named by their equations (`eDw`, `eW0`, `eRt`, `eR0`, `eEx`, `eWo`, `eRo`). Every thread is
within the table at every move with `Ex`, the counter does not fall or wrap in the window (`CtrUp`), each thread of
the dispatch runs `drain` safely up to each `M ≤ b` (`SafeRd`), and each thread in `Q` has its rely. -/
theorem site_feet {r : Run (arch lib Call Spawn)} {k kD : Nat} {L : PoolLayout} {rt : Runtime} {a b : Nat}
    (hNS : NoStopBefore r L.T b)
    (hp : Placed Closure0Closure1Closure12.code k) (hlibP : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (hnw : NoWrap L.p poolBytes)
    -- `drain` and the library
    (hC0 : MemCalls rt.loose Call) (hLA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc) (hpD : Placed ParallelDrain.code kD)
    (hT0 : 0 < L.T) (hT4 : 4 * L.T < 2 ^ 64) (htn : NoWrap (addrOf topologyLabel) topoBytes)
    {job : Job} {Inv : DataMem → Prop} {J R : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {W : Claim → BitVec 64 → Prop} {S : Nat} {stop : MachineState → Prop} (hst : ∀ s, stop s → AtStop s)
    (hroom : job.tasks + 4096 * (L.T + 2) ≤ 2 ^ 64)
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
    (eDw : Dw = fun j m q ↦ (InD r D n X AtStop b j m ∧ WrD r j (n j) (X j) W S (wk j) (B j) m q) ∨
      (KpD D n b j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q))
    (eW0 : W0 = fun m q ↦ Wo0 m q ∨ Dw 0 m q)
    (eRt : Rt = fun j m q ↦
      (InD r D n X AtStop b j m ∧ RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m q) ∨ RoW j m q)
    (eR0 : R0 = fun m q ↦
      (InD r D n X AtStop b 0 m ∧ RdAt r 0 (n 0) (X 0) job (siteRd (X 0) R W S (wk 0)) m q) ∨ Ro0 m q)
    (eEx : Ex = fun j m ↦ InD r D n X AtStop b j m →
      FootAt r j m (WrD r j (n j) (X j) W S (wk j) (B j) m) (RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m) ∧
        XOn r j (X j) job (n j) (m + 1))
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
    (hl : DispLay X job J R W cell S ctr) (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks)
    (hm0 : Mapped (r.s a).mem ctr 8) (hJs : ∀ m, a < m → m ≤ b → SomeOn r J m)
    (hDT : ∀ j, D j → j < L.T)
    (sh : ∀ j, D j → Shape L.T job Inv J R eff W)
    (hrun : ∀ j, D j → SeqOffLib.Claims lib rt S L.T job (cell j) Inv J eff W (fun _ ↦ R) stop)
    (E : ∀ j, D j → SiteEntry r j (n j) (X j) job Inv J R (cell j) S (wk j) L.T (F j))
    {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    (hok : ∀ k, Call.ok (r.s k).lib) (hTh : OwnApart Call Th)
    (hlive : ∀ k q, DispB D X job J R W cell S ctr q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hbuf : ∀ j, D j → BufIn r j (n j) (B j)) (ha : ∀ j, D j → a ≤ n j)
    (hrunK : ∀ j m, KpD D n b j m → ∃ t, (r.s m).thr j = some t ∧ t.mode = .run)
    (hQ : ∀ j m, Q j m → ¬ InD r D n X AtStop b j m ∧ a ≤ m ∧ m < b)
    (hAq : ∀ j M, (∀ m, m < M → Q j m → ¬ IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D n X AtStop b) (KpD D n b) n X W S wk B Wo j' m')
          (RdS r (InD r D n X AtStop b) n X job R W S wk Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m))
    (hBq : ∀ i m, Q i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (WrS r (InD r D n X AtStop b) (KpD D n b) n X W S wk B Wo (r.who m) m)
        (RdS r (InD r D n X AtStop b) n X job R W S wk Ro (r.who m) m)) →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hCo : ∀ i j m, KpD D n b i m → ¬ InD r D n X AtStop b j m → j ≠ i →
      ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, KpD D n b i m → ¬ InD r D n X AtStop b j m → j ≠ i →
      ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, KpD D n b i m → KpD D n b j m → j ≠ i →
      ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ B j q)
    (hBc : ∀ j q, B j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → ¬ InD r D n X AtStop b j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    -- a worker's entry of `drain` in the window; `exited` at its exit; thread 0 out of `drain` and `Q`
    (hent : ∀ j n' t, 1 ≤ j → j < L.T → n' < b → (r.s n').thr j = some t →
      AtDrain k (sp0 j - 376#64) L.p (view t.st ((r.s n').view (arch lib Call Spawn) j)) →
      D j ∧ n j = n' ∧ X j = (view t.st ((r.s n').view (arch lib Call Spawn) j)).data)
    (hmX : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (exitedAt L.p) 8)
    (h0o : ∀ m, m < b → ¬ InD r D n X AtStop b 0 m → ¬ Q 0 m →
      FootAt r 0 m (fun q ↦ Wo0 m q ∨ (KpD D n b 0 m ∧ WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) m q)) (Ro0 m))
    -- a worker's `drain` keeps the pool's words (`F`) and its own (`WorkerWords`): entered at RSP `sp - 8`, its
    -- claims' stack in its stack, the counter and the claims' bytes off its words
    (hFw : ∀ j, 1 ≤ j → j < L.T → D j → F j = WordByte L.p)
    (hXsp : ∀ j, 1 ≤ j → j < L.T → D j → rspOf (X j) = (sp0 j - 376#64) - 8#64) (hS200 : S + 200 < 2 ^ 64)
    (hOwnS : ∀ j, 1 ≤ j → j < L.T → D j → ∀ q, Own (X j) S q → InRange (L.stack j).1 (L.stack j).2 q)
    (hcw : ∀ j, 1 ≤ j → j < L.T → ∀ q, InRange ctr 8 q → ¬ WorkerWords L j q)
    (hWw : ∀ j, 1 ≤ j → j < L.T → ∀ c q, W c q → ¬ WorkerWords L j q) :
    (∀ j m, FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m)
      (PoolRd (· < b) L.T Rt R0 j m) ∧ Ex j m) ∧
    CtrUp r ctr a b ∧
    (∀ j M, D j → n j ≤ M → M ≤ b →
      SafeRd r j (n j) (F := F j) (X j) job (SiteJ Inv J (cell j) (wk j) (X j) S) AtStop (siteW (X j) W S (wk j))
        (siteRd (X j) R W S (wk j)) M) ∧
    ∀ i m, Q i m → ¬ IS r i m →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  -- the table's pieces, by their equations
  have dwD : ∀ j m q, InD r D n X AtStop b j m → WrD r j (n j) (X j) W S (wk j) (B j) m q → Dw j m q := by
    subst eDw; exact fun _ _ _ h1 h2 ↦ .inl ⟨h1, h2⟩
  have dwE : ∀ j m q, KpD D n b j m → WrE r j (n j) (X j) W S (wk j) (B j) m q → Dw j m q := by
    subst eDw; exact fun _ _ _ h1 h2 ↦ .inr ⟨h1, h2⟩
  have rtD : ∀ j m q, InD r D n X AtStop b j m → RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m q →
      Rt j m q := by
    subst eRt; exact fun _ _ _ h1 h2 ↦ .inl ⟨h1, h2⟩
  have r0D : ∀ m q, InD r D n X AtStop b 0 m → RdAt r 0 (n 0) (X 0) job (siteRd (X 0) R W S (wk 0)) m q →
      R0 m q := by
    subst eR0; exact fun _ _ h1 h2 ↦ .inl ⟨h1, h2⟩
  have exE : ∀ j m, Ex j m → InD r D n X AtStop b j m →
      FootAt r j m (WrD r j (n j) (X j) W S (wk j) (B j) m) (RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m) ∧
        XOn r j (X j) job (n j) (m + 1) := by
    subst eEx; exact fun _ _ h ↦ h
  have exI : ∀ j m, (InD r D n X AtStop b j m →
      FootAt r j m (WrD r j (n j) (X j) W S (wk j) (B j) m) (RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m) ∧
        XOn r j (X j) job (n j) (m + 1)) → Ex j m := by
    subst eEx; exact fun _ _ h ↦ h
  -- a thread of the dispatch writing within `Dw` is within the table
  have hdw : ∀ j m q, m < b → D j → Dw j m q → PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m q := by
    intro j m q _ hD h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .inr (.inl ⟨rfl, by subst eW0; exact .inr h⟩)
    · exact .inr (.inr ⟨hj, hDT j hD, .inr (.inr (.inr (.inr h)))⟩)
  -- the site's footprint out of `drain` (`Wo`, `Ro`) within the table
  have hwo : ∀ j m q, Wo j m q → PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m q := by
    subst eWo
    rintro j m q (⟨rfl, h⟩ | ⟨h1, h2, h⟩)
    · exact .inr (.inl ⟨rfl, by subst eW0; exact .inl h⟩)
    · refine .inr (.inr ⟨h1, h2, ?_⟩)
      rcases h with h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]
  have hro : ∀ j m q, Ro j m q → PoolRd (· < b) L.T Rt R0 j m q := by
    subst eRo
    rintro j m q (⟨rfl, h⟩ | ⟨h1, h2, h⟩)
    · exact .inr (.inl ⟨rfl, by subst eR0; exact .inr h⟩)
    · exact .inr (.inr ⟨h1, h2, by subst eRt; exact .inr h⟩)
  have hrt : ∀ j m q, InD r D n X AtStop b j m → RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m q →
      PoolRd (· < b) L.T Rt R0 j m q := by
    intro j m q hin h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .inr (.inl ⟨rfl, r0D m q hin h⟩)
    · exact .inr (.inr ⟨hj, hDT j hin.1, rtD j m q hin h⟩)
  -- the table's footprint and `Ex` at a move of the window give the site's
  have hcv : ∀ j m, m < b →
      FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m) (PoolRd (· < b) L.T Rt R0 j m) ∧
        Ex j m →
      FootAt r j m (WrS r (InD r D n X AtStop b) (KpD D n b) n X W S wk B Wo j m)
        (RdS r (InD r D n X AtStop b) n X job R W S wk Ro j m) := by
    intro j m hmb ⟨hf, hx⟩
    by_cases hin : InD r D n X AtStop b j m
    · exact (exE j m hx hin).1.mono (fun q h ↦ .inl ⟨hin, h⟩) fun q h ↦ .inl ⟨hin, h⟩
    subst eDw eW0 eRt eR0 eWo eRo
    refine hf.mono (fun q h ↦ .inr ⟨hin, ?_⟩) fun q h ↦ .inr ⟨hin, ?_⟩
    · rcases h with hM | ⟨rfl, hw | ⟨hi, -⟩ | hd⟩ | ⟨h1, h2, hw⟩
      · exact absurd hmb hM
      · exact .inl (.inl ⟨rfl, hw⟩)
      · exact absurd hi hin
      · exact .inr hd
      · rcases workerFoot_cases hw with ho | ⟨hi, -⟩ | hd
        · exact .inl (.inr ⟨h1, h2, ho⟩)
        · exact absurd hi hin
        · exact .inr hd
    · rcases h with hM | ⟨rfl, ⟨hi, -⟩ | ho⟩ | ⟨h1, h2, ⟨hi, -⟩ | ho⟩
      · exact absurd hmb hM
      · exact absurd hi hin
      · exact .inl ⟨rfl, ho⟩
      · exact absurd hi hin
      · exact .inr ⟨h1, h2, ho⟩
  -- the words a worker's `drain` keeps: off what `drain` writes, and the library's never
  have hKd : ∀ j, 1 ≤ j → j < L.T → D j → ∀ q, FWordByte (sp0 j - 376#64) q ∨
        XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
      ¬ InRange (frame (X j)) 88 q ∧ ¬ InRange ctr 8 q ∧ ¬ Own (X j) S q ∧ ∀ c, ¬ W c q := fun j hj hjT hD q hq ↦
    have hno := words_not_own (hPF0 j hj hjT).hY (hXsp j hj hjT hD) hS200 (hOwnS j hj hjT hD) hq
    have hw := words_in (hPF0 j hj hjT) hq
    ⟨fun hf ↦ hno (own_fr (hl.geo j) hf), fun hc ↦ hcw j hj hjT q hc hw, hno, fun c hc ↦ hWw j hj hjT c q hc hw⟩
  have hKl : ∀ j, 1 ≤ j → j < L.T → ∀ k q, FWordByte (sp0 j - 376#64) q ∨
        XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
      ¬ Call.own (r.s k).lib q := fun j hj hjT k q hq ↦ by
    have P := hPF0 j hj hjT
    rcases words_in P hq with h | h | h
    · exact P.hOA _ q ⟨j, hjT, .inl h⟩
    · exact P.hOA _ q ⟨j, hjT, .inr (.inl h)⟩
    · exact P.hcown k q h
  -- the site's pieces: none of the dispatch's bytes the library's
  have hroom' : job.tasks + 4096 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _) hroom
  have hlo : ∀ k q, DispB D X job J R W cell S ctr q → ¬ Call.own (r.s k).lib q := fun k q hq ↦ by
    rcases hlive k q hq with h | h | h
    · exact ownOff_of hAC (hok k) (.inl h)
    · exact ownOff_of hAC (hok k) (.inr h)
    · exact hTh _ q h
  have hLg : ∀ j, D j → ∀ k, siteLg Call (X j) job J R (cell j) S (r.s k).lib := fun j hD k q hq ↦
    hlo k q (hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr ⟨j, hD, h⟩)))
      fun h ↦ .inr (.inr (.inl (hl.ctrX j ▸ h))))
  have hlb : ∀ i m, KpD D n b i m → r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q := fun i m hi _ q hq ↦
    hlo (m + 1) q (hq.elim (fun h ↦ .inr (.inr (.inr ⟨i, hi.1, h⟩)))
      fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦ .inr (.inl ⟨_, h⟩))
  have hlc : ∀ m q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q := fun m q h ↦
    hlo (m + 1) q (.inr (.inr (.inl h)))
  have hInKp : ∀ j m, InD r D n X AtStop b j m → KpD D n b j m := fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have hKp : ∀ j m, KpD D n b j m → a ≤ n j ∧ n j ≤ m ∧ m < b := fun j _ h ↦ ⟨ha j h.1, h.2⟩
  -- thread `i`'s rely in `drain` at a move, from the table's footprints below it and the mover's
  have hRl : ∀ i m, (∀ j m', m' < m →
        FootAt r j m' (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m')
          (PoolRd (· < b) L.T Rt R0 j m') ∧ Ex j m') → KpD D n b i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 (r.who m) m)
        (PoolRd (· < b) L.T Rt R0 (r.who m) m) ∧ Ex (r.who m) m) →
      Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m)
        ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
      NoRd r i (n i) (X i) W S (wk i) m ∧
      RelyRest (X i) J S ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
    fun i m hg hi hn hf ↦
    site_rely_at hl hc0 hm0 hroom hJs (fun j _ h ↦ hbuf j h.1) hInKp hKp (fun j _ h ↦ hDT j h.1) hrunK hCo hCr hB0
      hBc hCc hlb hlc h0
      (fun j m' _ h2 ↦ ⟨hcv j m' (by have := hi.2.2; omega) (hg j m' h2), fun hin ↦ (exE j m' (hg j m' h2).2 hin).2⟩)
      hi hn fun hw ↦ ⟨hcv _ m hi.2.2 (hf hw), fun hin ↦ (exE _ m (hf hw).2 hin).2⟩
  -- a thread's `drain` up to `M ≤ b`, its rely from the table's footprints below `M`
  have hsafe : ∀ M, M ≤ b → (∀ j m, m < M →
        FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m)
          (PoolRd (· < b) L.T Rt R0 j m) ∧ Ex j m) → ∀ j, D j → n j ≤ M →
      SafeRd r j (n j) (F := F j) (X j) job (SiteJ Inv J (cell j) (wk j) (X j) S) AtStop (siteW (X j) W S (wk j))
        (siteRd (X j) R W S (wk j)) M := fun M hMb hg j hD hnM ↦
    have hR := fun m (h1 : n j ≤ m) (h2 : m < M) (hIS : ¬ IS r j m) ↦
      hRl j m (fun j' m' h ↦ hg j' m' (by omega)) ⟨hD, h1, by omega⟩ hIS fun _ ↦ hg _ m h2
    entry_rd hC0 hLA hlibM hspM hpD hlibP hT0 hT4 hroom' htn hst DrainWalk.noMem_atStop hsys hsp (sh j hD) (hrun j hD)
      (E j hD) (hLg j hD) hnM (fun m h1 h2 hIS ↦ ⟨(hR m h1 h2 hIS).1, (hR m h1 h2 hIS).2.1⟩)
      (fun m h1 h2 hIS ↦ (hR m h1 h2 hIS).2.2)
  -- a thread in `drain` at `m`, with its rely at the moves of `drain` before `M > m`, is within `drain`'s footprint
  have hAd : ∀ j M, (∀ m, m < M → InD r D n X AtStop b j m → ¬ IS r j m →
        Lift.Keeps (KC r j (n j) (X j) job R W (cell j) S (wk j) m)
          ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) ∧
        NoRd r j (n j) (X j) W S (wk j) m ∧
        RelyRest (X j) J S ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → InD r D n X AtStop b j m →
        FootAt r j m (WrD r j (n j) (X j) W S (wk j) (B j) m)
          (RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m) ∧ XOn r j (X j) job (n j) (m + 1) := by
    intro j M hk m hm hj
    obtain ⟨hD, hnm, hmb, hne⟩ := hj
    have hin : ∀ m', n j ≤ m' → m' < m + 1 → InD r D n X AtStop b j m' := fun m' h1 h2 ↦
      ⟨hD, h1, by omega, fun n' h1' h2' ↦ hne n' h1' (by omega)⟩
    refine rd_foot (fun _ _ hw hq ↦ wrAt_ctr hl hw hq)
      (entry_rd hC0 hLA hlibM hspM hpD hlibP hT0 hT4 hroom' htn hst DrainWalk.noMem_atStop hsys hsp (sh j hD)
        (hrun j hD) (E j hD) (hLg j hD) (by omega)
        (fun m' h1 h2 hIS ↦ ⟨(hk m' (by omega) (hin m' h1 h2) hIS).1, (hk m' (by omega) (hin m' h1 h2) hIS).2.1⟩)
        (fun m' h1 h2 hIS ↦ (hk m' (by omega) (hin m' h1 h2) hIS).2.2)) hne (hbuf j hD) hnm
  -- the table, one induction with the site's
  have hF := pool_feet_at (r := r) (k := k) (L := L) (rt := rt) (Hz := (· < b)) (sp0 := sp0) (num := num) (Bo := Bo)
    (K := K) (Kb := Kb) (Dw := Dw) (W0 := W0) (St := St) (Ro := Rt) (R0 := R0) (Ex := Ex) (box := box)
    (In' := fun j m ↦ InD r D n X AtStop b j m ∨ Q j m)
    (Rl' := fun i m d d' ↦ (InD r D n X AtStop b i m →
      Lift.Keeps (KC r i (n i) (X i) job R W (cell i) S (wk i) m) d d' ∧ NoRd r i (n i) (X i) W S (wk i) m ∧
        RelyRest (X i) J S d d') ∧ (Q i m → Rq i m d d'))
    (hHz := fun m (hm : m < b) x hx ↦ hNS x (by omega)) (hHd := fun _ h ↦ Nat.lt_of_succ_lt h) (hp := hp) (hlibP := hlibP)
    (hl201 := hl201) (hl205 := hl205) (hsys := hsys) (hsp := hsp) (hst0 := hst0) (hnw := hnw) (h0 := h0)
    (hnone := hnone) (hmapG := hmapG) (hmapE := hmapE) (hmapEm := hmapEm) (hmapXm := hmapXm) (hT := hT)
    (hT32 := hT32) (hgen := hgen) (h0P := h0P) (hsite := hsite) (hPF0 := hPF0) (hPS0 := hPS0) (hlw := hlw)
    (mapF := mapF) (refused := refused) (hb0e := hb0e) (hpk := hpk) (hBo := hBo) (x0w := x0w) (xF := xF)
    (hSt := hSt) (hthr := hthr) (hS := hS) (hfK := hfK)
    (hRs := fun j m hs hm hIS t ht q h ↦ by subst eRt; exact .inr (hRs j m hs hm hIS t ht q h))
    (hRw := fun j m hj hjT hm q h ↦ by subst eRt; exact .inr (hRw j m hj hjT hm q h))
    (hrd := fun j m hj hjT hm hoff hIS t ht q h ↦ by subst eRt; exact .inr (hrd j m hj hjT hm hoff hIS t ht q h))
    (hap0 := hap0) (hPA := hPA) (hKb := hKb) (hDw := hDw) (h0S := h0S) (h0A := h0A) (h0C := h0C) (h0U := h0U)
    (hDS := hDS) (hDA := hDA) (hDC := hDC) (hDU := hDU) (hlib := hlib) (hD := hD) (hmap := hmap)
    (hDr := fun M hg (hM : M < b) j hj hjT ↦ by
      have hsf := fun M' (hM' : M' ≤ M) ↦ hsafe M' (by omega) fun j' m' h ↦ hg j' m' (by omega)
      -- `drain` keeps the loop frame's words and `CURRENT` and the count at each of its steps below `M`
      have hkeep : ∀ n' t, (r.s n').thr j = some t →
          AtDrain k (sp0 j - 376#64) L.p (view t.st ((r.s n').view (arch lib Call Spawn) j)) →
          ∀ m, n' ≤ m → m < M →
          (∀ n'', n' ≤ n'' → n'' ≤ m →
            ¬ Ended r j (view t.st ((r.s n').view (arch lib Call Spawn) j)).data AtStop n'') → IS r j m →
          Lift.Keeps (fun q ↦ FWordByte (sp0 j - 376#64) q ∨
              XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q)
            ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) := by
        intro n' t ht hat m h1 h2 hne hIS
        obtain ⟨hD, rfl, hX⟩ := hent j n' t hj hjT (by omega) ht hat
        rw [← hX] at hne
        exact keep_of_safeRd (hsf (m + 1) (by omega) j hD (by omega)) h1 hne hIS
          (fun q hq ↦ have hk := hKd j hj hjT hD q hq
            not_wrAt_of hk.1 (by rw [hl.ctrX j]; exact hk.2.1) (fun _ _ h ↦ h.elim (hk.2.2.2 _) hk.2.2.1) m)
          (hKl j hj hjT (m + 1))
      refine ⟨fun n' t ht _ hat _ _ M' h1 h2 _ _ _ ↦ ?_, fun n' t ht _ hat _ _ m h1 h2 hne hIS q hq ↦
        hkeep n' t ht hat m h1 h2 hne hIS q (.inl hq), fun n' t ht _ hat _ _ m h1 h2 hne hIS q hq ↦
        hkeep n' t ht hat m h1 h2 hne hIS q (.inr hq)⟩
      obtain ⟨hD, rfl, hX⟩ := hent j n' t hj hjT (by omega) ht hat
      rw [← hX]
      have h := hsf M' h2 j hD h1
      rw [hFw j hj hjT hD] at h
      exact ⟨_, safe_of_foot r j (n j) (foot_of_rd r j (n j) h)⟩)
    (hdr := fun j m hj hjT (hmb : m < b) ⟨n', t₀, hnm, ht₀, hat, hne⟩ ↦ by
      obtain ⟨hD, rfl, hX⟩ := hent j n' t₀ hj hjT (by omega) ht₀ hat
      rw [← hX] at hne
      exact .inl ⟨hD, hnm, hmb, hne⟩)
    (hret := fun j m hj hjT (hmb : m < b) hg ⟨t, ht, hr, hw, n', e, t₀, hne, hem, ht₀, hat, hnE, hstill⟩ ↦ by
      obtain ⟨hD, rfl, hX⟩ := hent j n' t₀ hj hjT (by omega) ht₀ hat
      rw [← hX] at hnE
      -- its buffer at `e` names only what `drain` left: at its entry `B j`, after a move in `drain` by `wrE_after`
      have hb : BufIn r j e (WrE r j (n j) (X j) W S (wk j) (B j) e) := by
        rcases Nat.eq_or_lt_of_le hne with h | h
        · rw [← h]; exact (hbuf j hD).mono fun _ h ↦ .inl h
        · have hin : InD r D n X AtStop b j (e - 1) :=
            ⟨hD, by omega, by omega, fun n' g1 g2 ↦ hnE n' g1 (by omega)⟩
          have hb := wrE_after (exE j (e - 1) (hg j (e - 1) (by omega)).2 hin).1
            (fun q hq ↦ by rw [hl.ctrX j]; exact hBc j q hq) (fun q hw hq ↦ wrAt_ctr hl hw hq) (by omega)
          rwa [show e - 1 + 1 = e by omega] at hb
      exact (ret_foot hsys hsp hp hl205 hnw (Wo := fun _ _ q ↦ InRange (exitedAt L.p) 8 q) hD hne hem hmb hb hstill
        ht hr hw (hmX j m hj hjT) fun _ h ↦ h).mono
        (fun q h ↦ h.elim .inl fun h ↦ .inr (dwE j m q h.1 h.2)) fun q h ↦ by
          subst eRt; exact .inr (hXR j m hj hjT hmb q h))
    (h0F := fun m (hmb : m < b) _ hn ↦
      (h0o m hmb (fun h ↦ hn (.inl h)) fun h ↦ hn (.inr h)).mono
        (fun q h ↦ by subst eW0; exact h.elim .inl fun h ↦ .inr (dwE 0 m q h.1 h.2))
        fun q h ↦ by subst eR0; exact .inr h)
    (hEo := fun j m hn ↦ exI j m fun h ↦ absurd (.inl h) hn)
    (hA := fun j M hrely m hmM hg hin ↦ by
      rcases hin with hin | hq
      · have h := hAd j M (fun m' h1 h2 h3 ↦ (hrely m' h1 (.inl h2) h3).1 h2) m hmM hin
        exact ⟨h.1.mono (fun q hw ↦ hdw j m q hin.2.2.1 hin.1 (dwD j m q hin hw)) fun q hr ↦ hrt j m q hin hr,
          exI j m fun _ ↦ h⟩
      · obtain ⟨hnq, -, hmb⟩ := hQ j m hq
        have h := hAq j M (fun m' h1 h2 h3 ↦ (hrely m' h1 (.inr h2) h3).2 h2) m hmM
          (fun j' m' _ h2 ↦ hcv j' m' (by omega) (hg j' m' h2)) hq
        exact ⟨h.mono (fun q hw ↦ hw.elim (hwo j m q) fun h ↦ hdw j m q hmb h.1.1 (dwE j m q h.1 h.2))
          (hro j m), exI j m fun h ↦ absurd h hnq⟩)
    (hB := fun i m hg hin hn hmv ↦
      ⟨fun hIn ↦ hRl i m hg (hInKp i m hIn) hn hmv, fun hq ↦
        hBq i m hq hn fun hw ↦ hcv _ m (hQ i m hq).2.2 (hmv hw)⟩)
  refine ⟨hF, ?_, fun j M hD h1 h2 ↦ hsafe M h2 (fun j' m _ ↦ hF j' m) j hD h1, fun i m hq hn ↦
    hBq i m hq hn fun hw ↦ hcv _ m (hQ i m hq).2.2 (hF _ m)⟩
  exact (ctrUp_feet (T := L.T) hl hc0 hm0 hroom (In := InD r D n X AtStop b) (n := n)
    (fun j _ h ↦ ⟨hDT j h.1, h.2.1⟩) (fun m _ h2 ↦ hcv _ m h2 (hF _ m))
    (fun m q h1 h2 hq hw ↦ wrS_ctr hl hBc hCc h1 h2 hq hw) (fun m _ _ hin ↦ (exE _ m (hF _ m).2 hin).2) hlc).1

/-- **`site_feet`'s `hCo`, `hCr` and `hCc` from the layout**, at its `Wo`/`Ro`: thread 0's by `site0_apart`'s
premises (what it writes lies in `Z`, what it reads in `Zr`), a worker's own footprint (`WorkerOwn`) apart from every
other thread's `KR` of the dispatch, from the claims' bytes and from the counter (`hOK`, `hOW`, `hOc`), and its reads
out of `drain` (`RoW`) apart from the claims' bytes and the other threads' stacks (`hRW`, `hRO`). -/
theorem site_apart {X : Nat → MachineData} {job : Job} {R : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    {cell : Nat → BitVec 64} {S : Nat} {ctr : BitVec 64} {wk : Nat → Nat} {r : Run (arch lib Call Spawn)}
    {D : Nat → Prop} {n : Nat → Nat} {b T : Nat} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo : Nat → BitVec 64 → Prop} {Wo0 Ro0 : Nat → BitVec 64 → Prop} {RoW : Nat → Nat → BitVec 64 → Prop}
    {Z Zr : BitVec 64 → Prop} (hWZ : ∀ m q, Wo0 m q → Z q) (hRZ : ∀ m q, Ro0 m q → Zr q)
    (hZK : ∀ i q, D i → i ≠ 0 → Z q → ¬ KR (X i) job R (cell i) S q) (hZW : ∀ c q, Z q → ¬ W c q)
    (hZc : ∀ q, Z q → ¬ InRange ctr 8 q) (hZrW : ∀ c q, Zr q → ¬ W c q)
    (hZrO : ∀ i q, D i → i ≠ 0 → Zr q → ¬ Own (X i) S q)
    (hOK : ∀ i j q, D i → j ≠ i → 1 ≤ j → j < T → WorkerOwn p (sp j) (Bo j) q → ¬ KR (X i) job R (cell i) S q)
    (hOW : ∀ j c q, 1 ≤ j → j < T → WorkerOwn p (sp j) (Bo j) q → ¬ W c q)
    (hOc : ∀ j q, 1 ≤ j → j < T → WorkerOwn p (sp j) (Bo j) q → ¬ InRange ctr 8 q)
    (hRW : ∀ j m c q, 1 ≤ j → j < T → RoW j m q → ¬ W c q)
    (hRO : ∀ i j m q, D i → j ≠ i → 1 ≤ j → j < T → RoW j m q → ¬ Own (X i) S q) :
    let Wo := fun j m q ↦ (j = 0 ∧ Wo0 m q) ∨ (1 ≤ j ∧ j < T ∧ WorkerOwn p (sp j) (Bo j) q)
    let Ro := fun j m q ↦ (j = 0 ∧ Ro0 m q) ∨ (1 ≤ j ∧ j < T ∧ RoW j m q)
    (∀ i j m, KpD D n b i m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q) ∧
    (∀ i j m, KpD D n b i m → j ≠ i → ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Ro j m q) ∧
    (∀ j m q, InRange ctr 8 q → ¬ Wo j m q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i j m hi hji q hK (⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
    · exact kc_apart (P := Z) (fun q hq ↦ hZK i q hi.1 (Ne.symm hji) hq) hZW q hK (hWZ m q hw)
    · exact kc_apart (P := WorkerOwn p (sp j) (Bo j)) (fun q hq ↦ hOK i j q hi.1 hji h1 h2 hq)
        (fun c q hq ↦ hOW j c q h1 h2 hq) q hK hw
  · rintro i j m hi hji q ⟨_, _, _, _, -, -, -, -, hs⟩ (⟨rfl, hro⟩ | ⟨h1, h2, hro⟩)
    · exact hs.elim (hZrW _ q (hRZ m q hro)) (hZrO i q hi.1 (Ne.symm hji) (hRZ m q hro))
    · exact hs.elim (hRW j m _ q h1 h2 hro) (hRO i j m q hi.1 hji h1 h2 hro)
  · rintro j m q hq (⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
    · exact hZc q (hWZ m q hw) hq
    · exact hOc j q h1 h2 hw hq

end

end ProverAsm.Threads.Pool

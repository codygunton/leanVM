import ProverX64V3Clmul.Runtime.Threads.Pool.JointSite
import ProverX64V3Clmul.Runtime.Threads.Pool.Position

/-!
# A dispatch's threads at a site, together (threads, step 2)

`site_keeps` (`Pool/JointSite.lean`) at a site whose claims are a confined walk (`Site/Generic.lean`): the threads
`D` of one dispatch, thread `j` entering `drain` at `n j` with its frame data `X j` (`SiteEntry`). Thread `j` is in
`drain` at `m` (`InD`) from `n j` until it first stands where `drain` has ended (`Ended`, at its return or a stop
entry), within the window `[a, b)`; it needs its rely from `n j` to `b` (`KpD`).

- `entry_rd`: one thread's `drain` up to `M` (`site_drain_rd`), its rely from `KC` kept, `NoRd` and `RelyRest`;
- `rd_foot`: from that up to `m + 1`, a thread still in `drain` at `m` is within its footprint there;
- `site_dispatch`: every thread of the dispatch has its rely at every move of the window after its entry, and so
  `SafeRd` up to every `M` in the window, and every thread is within its footprint at every move.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64 ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk
open ProverAsm.Threads.Lift (IS)
open ProverAsm.Runtime.DrainWalk (Geo)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {job : Job} {Inv : DataMem → Prop} {J R : BitVec 64 → Prop}
  {eff : Claim → DataMem → DataMem} {W : Claim → BitVec 64 → Prop} {S T : Nat} {rt : Runtime}
  {stop Stp : MachineState → Prop} {k : Nat}

/-- **Thread `j` enters `drain` at `n`** with the frame data `x` at a site: the site's layout and what `drain`
needs of memory there, and the thread at `drain`'s entry on its view within `relyR`. -/
structure SiteEntry (r : Run (arch lib Call Spawn)) (j n : Nat) (x : MachineData) (job : Job)
    (Inv : DataMem → Prop) (J R : BitVec 64 → Prop) (cell : BitVec 64) (S wk T : Nat) (F : BitVec 64 → Prop) :
    Prop where
  g : Geo x
  ha : Apart (frame x) 88 (slotAt job) 8
  hsc : Apart (slotAt job) 8 (ctrAt x) 8
  hx : Mapped x.dmem (rspOf x) 8
  hal : (ctrAt x).toNat % 8 = 0
  hs : SiteLay x job J R cell S wk T F
  fFr : ∀ q, F q → ¬ InRange (frame x) 88 q
  fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q
  hf : Mapped x.dmem (frame x) 88
  htop : TopologyAt T x.dmem
  hjob : JobAt (reg x .rdi) job x.dmem
  hdf : x.df = false
  hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes
  hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry
  hJ : SiteJ Inv J cell wk x S x.dmem
  thr : ∃ t, (r.s n).thr j = some t ∧ t.mode = .run ∧
    Lift.At (relyR x job J R cell S) t ((r.s n).view (arch lib Call Spawn) j) ⟨x, Kraken.label! drainLabel⟩

/-- **One thread's `drain` up to `M`, its rely from `KC` kept**, `NoRd` and the rest of `relyR` (`RelyRest`) at
each move from its entry up to `M` that is not its step (`site_drain_rd`). -/
theorem entry_rd (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : job.tasks + 4096 ≤ 2 ^ 64)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {j n : Nat} {x : MachineData} {cell : BitVec 64} {wk : Nat} {F : BitVec 64 → Prop}
    (sh : Shape T job Inv J R eff W) (hrun : SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop)
    (E : SiteEntry r j n x job Inv J R cell S wk T F) (hg : ∀ k, siteLg Call x job J R cell S (r.s k).lib) {M : Nat}
    (hnM : n ≤ M)
    (hk : ∀ m, n ≤ m → m < M → ¬ IS r j m →
      Lift.Keeps (KC r j n x job R W cell S wk m)
        ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) ∧
      NoRd r j n x W S wk m)
    (hrest : ∀ m, n ≤ m → m < M → ¬ IS r j m →
      RelyRest x J S ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) :
    SafeRd r j n (F := F) x job (SiteJ Inv J cell wk x S) Stp (siteW x W S wk) (siteRd x R W S wk) M := by
  obtain ⟨t, ht, hr, hat⟩ := E.thr
  exact site_drain_rd (tb := t.tb) sh hrun hC0 hA hlibM hsp hp hlib E.g hT hT4 hroom E.ha E.hsc E.hx E.hal E.hs
    E.fFr E.fCtr hst hNM E.hf E.htop E.hjob E.hdf htn E.hta E.hsl E.hJ hsys hspL r hg j n M hnM
    (fun m h1 h2 hIS _ ↦ relyR_of_keeps (hk m h1 h2 hIS).1 (hrest m h1 h2 hIS))
    (fun m₀ v b w hn hx hwb m h1 h2 hIS _ ↦
      relyC_of_keeps (hk m (by omega) h2 hIS).1 (hrest m (by omega) h2 hIS) hn h1 hx hwb)
    (fun m₀ v b w hn hx hwb ↦ noReadOn_of_noRd hn hx hwb fun k h1 h2 hIS ↦ (hk k (by omega) h2 hIS).2)
    t ht rfl hr hat

/-- **A thread still in `drain` at `m` is within its footprint there**, from `SafeRd` up to `m + 1`: an end of
`drain` at or before `m` would be a moment where it has `Ended`. Of its `lock xadd`s up to `m`, only the last starts
past the tasks (`XOn`). -/
theorem rd_foot {j n m : Nat} {x : MachineData} {wk : Nat} {F B : BitVec 64 → Prop} {J' : DataMem → Prop}
    (hc : ∀ m' q, WrAt r j n x (siteW x W S wk) m' q → InRange (ctrAt x) 8 q → ∃ v b, XaddAt r j m' (ctrAt x) v b)
    (h : SafeRd r j n (F := F) x job J' Stp (siteW x W S wk) (siteRd x R W S wk) (m + 1))
    (hne : ∀ n', n ≤ n' → n' ≤ m → ¬ Ended r j x Stp n') (h0 : BufIn r j n B) (hnm : n ≤ m) :
    FootAt r j m (WrD r j n x W S wk B m) (RdAt r j n x job (siteRd x R W S wk) m) ∧ XOn r j x job n (m + 1) := by
  rcases h with ⟨-, hft, hrd, hxo⟩ | ⟨n', h1, h2, -, -, hft, hrd, hxo, t', ht', hr', hend⟩
  · exact ⟨foot_in_drain hc h0 hft hrd hnm (Nat.lt_succ_self m), hxo⟩
  · rcases Nat.lt_or_ge m n' with h | h
    · exact ⟨foot_in_drain hc h0 hft hrd hnm h, fun a b v b₁ v' b₂ h1 h2 h3 ↦ hxo a b v b₁ v' b₂ h1 h2 (by omega)⟩
    · exact absurd (ended_of ht' hr' hend) (hne n' h1 h)

/-- Thread `j` of the dispatch `D` is in `drain` at `m`: from its entry `n j`, within the window, not yet where
`drain` has ended. -/
def InD (r : Run (arch lib Call Spawn)) (D : Nat → Prop) (n : Nat → Nat) (X : Nat → MachineData)
    (Stp : MachineState → Prop) (b j m : Nat) : Prop :=
  D j ∧ n j ≤ m ∧ m < b ∧ ∀ n', n j ≤ n' → n' ≤ m → ¬ Ended r j (X j) Stp n'

/-- Thread `j` of the dispatch `D` needs its rely at `m`: from its entry `n j`, within the window. -/
def KpD (D : Nat → Prop) (n : Nat → Nat) (b j m : Nat) : Prop := D j ∧ n j ≤ m ∧ m < b

variable {X : Nat → MachineData} {cell : Nat → BitVec 64} {wk : Nat → Nat} {ctr : BitVec 64}

/-- **The program's bytes of a dispatch**: the job's (`J`), the claims' (`W`), the counter's, and what each thread of
the dispatch keeps (`KR`: `drain`'s bytes, what the claims read, its stack, its `WORKER_ID` cell, the GOT slots). The
library owns none of them in any state of the run: each is a byte of a live block, of the image, or of a thread's own
bytes (`hlive`; `ownOff_of`, `OwnApart`). -/
def DispB (D : Nat → Prop) (X : Nat → MachineData) (job : Job) (J R : BitVec 64 → Prop)
    (W : Claim → BitVec 64 → Prop) (cell : Nat → BitVec 64) (S : Nat) (ctr q : BitVec 64) : Prop :=
  J q ∨ (∃ c, W c q) ∨ InRange ctr 8 q ∨ ∃ j, D j ∧ KR (X j) job R (cell j) S q

/-- **A dispatch's threads at a site, together.** The threads `D`, below `T` (`hDT`), thread `j` entering `drain` at
`n j` with `X j` (`SiteEntry`, its claims a confined walk with the site's `Shape`), their layout (`DispLay`), the
counter mapped and at most the tasks at the window's start `a` (`hm0`, `hc0`) with room for `T + 2` batches past
them (`hroom`), what their buffers held at their entries (`B`, apart from the others' `KC`: `hB0`, and from the
counter: `hBc`), no entry unmapping a byte of the job in the window (`hJs`), what the threads out of `drain` write
and read in the window (`hC`, `hCo`, `hCr`, and never the counter: `hCc`; the threads in `Q`, the dispatcher at its
site's code, given their own rely `Rq`: `hAq`, `hBq`), none of the dispatch's bytes the library's (each a byte
of a live block, of the image or of a thread's own, in every state in order: `hlive`, `hAC` from `AllocCalls`, `hok`,
`hTh`), and one value per byte in each group of the start's buffers (`h0`): the counter does not fall or wrap in
the window (`CtrUp`), each thread of the dispatch runs `drain` safely up to every `M` of the window (`SafeRd`), each
thread in `Q` has its rely, and every thread is within its footprint at every move of the window. -/
theorem site_dispatch (hC0 : MemCalls rt.loose Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) (hlib : LibOffProg lib)
    (hT : 0 < T) (hT4 : 4 * T < 2 ^ 64) (hroom : job.tasks + 4096 * (T + 2) ≤ 2 ^ 64)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hst : ∀ s, stop s → Stp s) (hNM : DrainWalk.NoMem Stp)
    (hsys : lib (Kraken.label! "syscall")) (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hl : DispLay X job J R W cell S ctr) {a b : Nat} (hc0 : wordOf (r.s a).mem ctr 8 ≤ job.tasks)
    (hm0 : Mapped (r.s a).mem ctr 8) (hJs : ∀ m, a < m → m ≤ b → SomeOn r J m)
    {D : Nat → Prop} {n : Nat → Nat} {F B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (hDT : ∀ j, D j → j < T)
    (sh : ∀ j, D j → Shape T job Inv J R eff W)
    (hrun : ∀ j, D j → SeqOffLib.Claims lib rt S T job (cell j) Inv J eff W (fun _ ↦ R) stop)
    (E : ∀ j, D j → SiteEntry r j (n j) (X j) job Inv J R (cell j) S (wk j) T (F j))
    {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    (hok : ∀ k, Call.ok (r.s k).lib) (hTh : OwnApart Call Th)
    (hlive : ∀ k q, DispB D X job J R W cell S ctr q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hbuf : ∀ j, D j → BufIn r j (n j) (B j)) (ha : ∀ j, D j → a ≤ n j)
    (hrunK : ∀ j m, KpD D n b j m → ∃ t, (r.s m).thr j = some t ∧ t.mode = .run)
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop}
    (hQ : ∀ j m, Q j m → ¬ InD r D n X Stp b j m ∧ a ≤ m ∧ m < b)
    (hAq : ∀ j M, (∀ m, m < M → Q j m → ¬ IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D n X Stp b) (KpD D n b) n X W S wk B Wo j' m')
          (RdS r (InD r D n X Stp b) n X job R W S wk Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m))
    (hBq : ∀ i m, Q i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (WrS r (InD r D n X Stp b) (KpD D n b) n X W S wk B Wo (r.who m) m)
        (RdS r (InD r D n X Stp b) n X job R W S wk Ro (r.who m) m)) →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hC : ∀ j m, a ≤ m → m < b → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D n X Stp b) (KpD D n b) n X W S wk B Wo j' m')
          (RdS r (InD r D n X Stp b) n X job R W S wk Ro j' m')) → ¬ InD r D n X Stp b j m → ¬ Q j m →
      FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m))
    (hCo : ∀ i j m, KpD D n b i m → ¬ InD r D n X Stp b j m → j ≠ i →
      ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, KpD D n b i m → ¬ InD r D n X Stp b j m → j ≠ i →
      ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, KpD D n b i m → KpD D n b j m → j ≠ i →
      ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ B j q)
    (hBc : ∀ j q, B j q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → ¬ InD r D n X Stp b j m → ∀ q, InRange ctr 8 q → ¬ Wo j m q)
    (h0 : BufsOk (r.s 0)) :
    CtrUp r ctr a b ∧
    (∀ j M, D j → n j ≤ M → M ≤ b →
      SafeRd r j (n j) (F := F j) (X j) job (SiteJ Inv J (cell j) (wk j) (X j) S) Stp (siteW (X j) W S (wk j))
        (siteRd (X j) R W S (wk j)) M) ∧
    (∀ i m, Q i m → ¬ IS r i m →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) ∧
    ∀ j m, a ≤ m → m < b → FootAt r j m (WrS r (InD r D n X Stp b) (KpD D n b) n X W S wk B Wo j m)
      (RdS r (InD r D n X Stp b) n X job R W S wk Ro j m) := by
  have hroom' : job.tasks + 4096 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _) hroom
  have hlo : ∀ k q, DispB D X job J R W cell S ctr q → ¬ Call.own (r.s k).lib q := fun k q hq ↦ by
    rcases hlive k q hq with h | h | h
    · exact ownOff_of hAC (hok k) (.inl h)
    · exact ownOff_of hAC (hok k) (.inr h)
    · exact hTh _ q h
  have hg : ∀ j, D j → ∀ k, siteLg Call (X j) job J R (cell j) S (r.s k).lib := fun j hD k q hq ↦
    hlo k q (hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr ⟨j, hD, h⟩)))
      fun h ↦ .inr (.inr (.inl (hl.ctrX j ▸ h))))
  have hlb : ∀ i m, KpD D n b i m → r.who m ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q := fun i m hi _ q hq ↦
    hlo (m + 1) q (hq.elim (fun h ↦ .inr (.inr (.inr ⟨i, hi.1, h⟩)))
      fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦ .inr (.inl ⟨_, h⟩))
  have hlc : ∀ m q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q := fun m q h ↦
    hlo (m + 1) q (.inr (.inr (.inl h)))
  have hInKp : ∀ j m, InD r D n X Stp b j m → KpD D n b j m := fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have hKp : ∀ j m, KpD D n b j m → a ≤ n j ∧ n j ≤ m ∧ m < b := fun j _ h ↦ ⟨ha j h.1, h.2⟩
  -- a thread in `drain` at `m`, with its rely at the moves of `drain` before `M > m`, is within its footprint
  have hAd : ∀ j M, (∀ m, m < M → InD r D n X Stp b j m → ¬ IS r j m →
        Lift.Keeps (KC r j (n j) (X j) job R W (cell j) S (wk j) m)
          ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) ∧
        NoRd r j (n j) (X j) W S (wk j) m ∧
        RelyRest (X j) J S ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → InD r D n X Stp b j m →
        FootAt r j m (WrD r j (n j) (X j) W S (wk j) (B j) m)
          (RdAt r j (n j) (X j) job (siteRd (X j) R W S (wk j)) m) ∧ XOn r j (X j) job (n j) (m + 1) := by
    intro j M hk m hm hj
    obtain ⟨hD, hnm, hmb, hne⟩ := hj
    have hin : ∀ m', n j ≤ m' → m' < m + 1 → InD r D n X Stp b j m' := fun m' h1 h2 ↦
      ⟨hD, h1, by omega, fun n' h1' h2' ↦ hne n' h1' (by omega)⟩
    refine rd_foot (fun _ _ hw hq ↦ wrAt_ctr hl hw hq)
      (entry_rd hC0 hA hlibM hsp hp hlib hT hT4 hroom' htn hst hNM hsys hspL (sh j hD) (hrun j hD) (E j hD)
      (hg j hD) (by omega)
      (fun m' h1 h2 hIS ↦ ⟨(hk m' (by omega) (hin m' h1 h2) hIS).1, (hk m' (by omega) (hin m' h1 h2) hIS).2.1⟩)
      (fun m' h1 h2 hIS ↦ (hk m' (by omega) (hin m' h1 h2) hIS).2.2)) hne (hbuf j hD) hnm
  obtain ⟨hc, hK, hKq, hF⟩ := site_keeps hl hc0 hm0 hroom hJs (fun j _ h ↦ hbuf j h.1) hInKp hKp hQ
    (fun j _ h ↦ hDT j h.1) hrunK hAd hAq hBq hC hCo hCr hB0 hBc hCc hlb hlc h0
  exact ⟨hc, fun j M hD hnM hMb ↦ entry_rd hC0 hA hlibM hsp hp hlib hT hT4 hroom' htn hst hNM hsys hspL (sh j hD) (hrun j hD)
    (E j hD) (hg j hD) hnM
    (fun m h1 h2 hIS ↦ ⟨(hK j m ⟨hD, h1, by omega⟩ hIS).1, (hK j m ⟨hD, h1, by omega⟩ hIS).2.1⟩)
    (fun m h1 h2 hIS ↦ (hK j m ⟨hD, h1, by omega⟩ hIS).2.2), hKq, hF⟩

/-- **A thread's `drain` from a dispatch window, up to every moment before it ends**: `SafeRd` up to the window's
end `b` (`site_dispatch`) gives `SafeAt` up to every `M` before which `drain` has not ended, as `drain` ends before
`b` (`hend`: at the window's end, the next opening, every joined worker has exited). The clause of
`WorkerHyp.drain`. -/
theorem drain_of_window {i n b : Nat} {x : MachineData} {job : Job} {J' : DataMem → Prop}
    {Wc Rdc : Nat → Nat → BitVec 64 → Prop} {F : BitVec 64 → Prop}
    (hsafe : ∀ M, n ≤ M → M ≤ b → SafeRd r i n (F := F) x job J' Stp Wc Rdc M)
    (hend : ∃ n', n ≤ n' ∧ n' < b ∧ Ended r i x Stp n') :
    ∀ M, n ≤ M → (∀ n', n ≤ n' → n' < M → ¬ Ended r i x Stp n') → SafeAt r i n (F := F) x J' Stp M := by
  intro M h1 h2
  obtain ⟨n', a1, a2, a3⟩ := hend
  have hM : M ≤ b := Nat.le_of_not_lt fun h ↦ h2 n' a1 (by omega) a3
  rcases hsafe M h1 hM with ⟨hr, -⟩ | ⟨n'', b1, b2, b3, b4, -, -, -, b5⟩
  · exact .inl hr
  · exact .inr ⟨n'', b1, b2, b3, b4, b5⟩

/-- **A byte off `drain`'s frame, the counter and every claim's bytes is none `drain` writes** (`WrAt`). -/
theorem not_wrAt_of {i n : Nat} {x : MachineData} {Wc : Nat → Nat → BitVec 64 → Prop} {q : BitVec 64}
    (hf : ¬ InRange (frame x) 88 q) (hc : ¬ InRange (ctrAt x) 8 q) (hw : ∀ v w, ¬ Wc v w q) (j : Nat) :
    ¬ WrAt r i n x Wc j q := by
  rintro (h | ⟨h, -⟩ | ⟨-, v, -, w, -, -, -, -, h⟩)
  · exact hf h
  · exact hc h
  · exact hw v w h

/-- **`drain`, safe up to the move after a step of it, keeps the bytes `K` on the thread's view there**, `K` no byte
`drain` writes at that step (`WrAt`) nor one the library owns after it: `SafeRd` up to `m + 1` gives `FootOn` up to
there, `drain` not having ended up to `m`. -/
theorem keep_of_safeRd {i n m : Nat} {x : MachineData} {job : Job} {J' : DataMem → Prop}
    {Wc Rdc : Nat → Nat → BitVec 64 → Prop} {F : BitVec 64 → Prop}
    (hsafe : SafeRd r i n (F := F) x job J' Stp Wc Rdc (m + 1)) (hnm : n ≤ m)
    (hne : ∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i x Stp n') (hIS : IS r i m) {K : BitVec 64 → Prop}
    (hKW : ∀ q, K q → ¬ WrAt r i n x Wc m q) (hKl : ∀ q, K q → ¬ Call.own (r.s (m + 1)).lib q) :
    Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  have hfoot : FootOn r i n x Wc n (m + 1) := by
    rcases hsafe with ⟨-, hf, -⟩ | ⟨n'', b1, -, -, -, hf, -, -, t', ht', hr', he⟩
    · exact hf
    · rcases Nat.lt_or_ge n'' (m + 1) with h | h
      · exact absurd (ended_of ht' hr' he) (hne n'' b1 (by omega))
      · exact fun j g1 g2 ↦ hf j g1 (by omega)
  exact fun q hq ↦ (hfoot m hnm (Nat.lt_succ_self m) hIS).1 q ⟨hKW q hq, hKl q hq⟩

/-- **A thread's `drain` from a dispatch window keeps the bytes `K` on its view at each of its steps before it has
ended**, `K` no byte `drain` writes (`WrAt`: its frame, the counter, its claims' bytes) nor one the library owns:
`SafeRd` up to the step's next moment, inside the window since `drain` ends before `b` (`hend`), gives `FootOn`
there (`keep_of_safeRd`). `WorkerHyp.drainW`'s clause, with `K` the loop frame's two words (`FWordByte`). -/
theorem drainW_of_window {i n b : Nat} {x : MachineData} {job : Job} {J' : DataMem → Prop}
    {Wc Rdc : Nat → Nat → BitVec 64 → Prop} {F : BitVec 64 → Prop}
    (hsafe : ∀ M, n ≤ M → M ≤ b → SafeRd r i n (F := F) x job J' Stp Wc Rdc M)
    (hend : ∃ n', n ≤ n' ∧ n' < b ∧ Ended r i x Stp n') {K : BitVec 64 → Prop}
    (hKW : ∀ j q, K q → ¬ WrAt r i n x Wc j q) (hKl : ∀ k q, K q → ¬ Call.own (r.s k).lib q) :
    ∀ m, n ≤ m → (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i x Stp n') → IS r i m → ∀ q, K q →
      ((r.s (m + 1)).view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q := by
  intro m h1 h2 hIS q hq
  obtain ⟨n', a1, a2, a3⟩ := hend
  have hmb : m < b := Nat.lt_of_not_le fun h ↦ h2 n' a1 (by omega) a3
  exact keep_of_safeRd (hsafe (m + 1) (by omega) hmb) h1 h2 hIS (fun q hq ↦ hKW m q hq) (hKl (m + 1)) q hq

/-- **No worker is joined where a site's wait has ended**: `exited` is the entry word's joins, so by the balance no
worker is joined. -/
theorem not_joined_of_wait {p : BitVec 64} {T i b : Nat} (hi : 1 ≤ i) (hT : i < T) (hpool : PoolAt r p T b)
    (hw : (wordsAt (r.s b).mem p).exited = joins (wordsAt (r.s b).mem p).entry) : ¬ JoinedH r p i b :=
  fun hj ↦ joined_blocks (J := fun j ↦ JoinedH r p j b) hpool.2 hi hT hj hw

/-- **A worker's `drain` ends before the window does** (`drain_of_window`'s `hend`): entered at `n` joined, safe up
to the window's end `b` with `F` the pool's two words, and not joined at `b` (`not_joined_of_wait`). While `drain`
runs its steps are quiet on the words, so the worker would stay joined (`joinedH_stays`) through `b`. -/
theorem ended_before {p : BitVec 64} {i n b : Nat} {x : MachineData} {job : Job} {J' : DataMem → Prop}
    {Wc Rdc : Nat → Nat → BitVec 64 → Prop} (hlw : WordsOff r p i) (hnb : n ≤ b) (hjn : JoinedH r p i n)
    (hsafe : SafeRd r i n (F := WordByte p) x job J' Stp Wc Rdc b) (hout : ¬ JoinedH r p i b) :
    ∃ n', n ≤ n' ∧ n' < b ∧ Ended r i x Stp n' := by
  have hstay : Lift.Quiet r i (WordByte p) n b → JoinedH r p i b := fun hq ↦ by
    have h := joinedH_stays hlw hjn (b - n) (by rwa [Nat.add_sub_cancel' hnb])
    rwa [Nat.add_sub_cancel' hnb] at h
  rcases hsafe with ⟨⟨hq, -⟩, -⟩ | ⟨n', h1, h2, hq, -, -, -, -, t', ht', hr', hend⟩
  · exact absurd (hstay hq) hout
  · rcases Nat.lt_or_ge n' b with h | h
    · exact ⟨n', h1, h, ended_of ht' hr' hend⟩
    · exact absurd (hstay (by rwa [show n' = b by omega] at hq)) hout

end

end ProverAsm.Threads.Pool

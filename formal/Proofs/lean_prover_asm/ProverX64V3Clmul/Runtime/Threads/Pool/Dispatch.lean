import ProverX64V3Clmul.Runtime.Threads.Pool.JointSite
import ProverX64V3Clmul.Runtime.Threads.Pool.Position

/-!
# A dispatch's threads at a site, together (threads, step 2)

A site whose claims are a confined walk (`Site/Generic.lean`), for `Pool/SiteFeet.lean`'s `site_feet`: the drains
`D` of one dispatch, drain `u` entered by thread `th u` at `n u` with its frame data `X u` (`SiteEntry`). One thread
may run several drains of a dispatch, one after another. Drain `u` runs at `m` (`InD`) from `n u` until its thread
first stands where it has ended (`Ended`, at its return or a stop entry), within the window `[a, b)`; it needs its
rely from `n u` to `b` (`KpD`).

- `entry_rd`: one thread's `drain` up to `M` (`site_drain_rd`), its rely from `KC` kept, `NoRd` and `RelyRest`;
- `rd_foot`: from that up to `m + 1`, a thread still in `drain` at `m` is within its footprint there;
- `keep_of_safeRd`: `drain` safe up to the move after a step of it keeps what it does not write;
- `ended_before`: a worker's `drain` ends before the window does.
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
    (E : SiteEntry r j n x job Inv J R cell S wk T F) {M : Nat} (hnM : n ≤ M)
    (hg : ∀ k, k ≤ M → siteLg Call x job J R cell S (r.s k).lib)
    (hk : ∀ m, n ≤ m → m < M → ¬ IS r j m →
      Lift.Keeps (KC r j n x job R W cell S wk m)
        ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) ∧
      NoRd r j n x W S wk m)
    (hrest : ∀ m, n ≤ m → m < M → ¬ IS r j m →
      RelyRest x J S ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) :
    SafeRd r j n (F := F) x job (SiteJ Inv J cell wk x S) Stp (siteW x W S wk) (siteRd x R W S wk) M := by
  obtain ⟨t, ht, hr, hat⟩ := E.thr
  exact site_drain_rd (tb := t.tb) sh hrun hC0 hA hlibM hsp hp hlib E.g hT hT4 hroom E.ha E.hsc E.hx E.hal E.hs
    E.fFr E.fCtr hst hNM E.hf E.htop E.hjob E.hdf htn E.hta E.hsl E.hJ hsys hspL r j n M hnM hg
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

/-- Drain `u` of the dispatch `D` runs at `m`: from its entry `n u`, within the window, its thread `th u` not yet
where it has ended. -/
def InD (r : Run (arch lib Call Spawn)) (D : Nat → Prop) (th n : Nat → Nat) (X : Nat → MachineData)
    (Stp : MachineState → Prop) (b u m : Nat) : Prop :=
  D u ∧ n u ≤ m ∧ m < b ∧ ∀ n', n u ≤ n' → n' ≤ m → ¬ Ended r (th u) (X u) Stp n'

/-- Drain `u` of the dispatch `D` needs its rely at `m`: from its entry `n u`, within the window. -/
def KpD (D : Nat → Prop) (n : Nat → Nat) (b u m : Nat) : Prop := D u ∧ n u ≤ m ∧ m < b

variable {X : Nat → MachineData} {cell : Nat → BitVec 64} {wk : Nat → Nat} {ctr : BitVec 64}

/-- **The program's bytes of a dispatch**: the job's (`J`), the claims' (`W`), the counter's, and what each drain of
the dispatch keeps (`KR`: `drain`'s bytes, what the claims read, its stack, its `WORKER_ID` cell, the GOT slots). The
library owns none of them in any state of the run: each is a byte of a live block, of the image, or of a thread's own
bytes (`hlive`; `ownOff_of`, `OwnApart`). -/
def DispB (D : Nat → Prop) (X : Nat → MachineData) (job : Job) (J R : BitVec 64 → Prop)
    (W : Claim → BitVec 64 → Prop) (cell : Nat → BitVec 64) (S : Nat) (ctr q : BitVec 64) : Prop :=
  J q ∨ (∃ c, W c q) ∨ InRange ctr 8 q ∨ ∃ j, D j ∧ KR (X j) job R (cell j) S q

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

/-- **No worker is joined where a site's wait has ended**: `exited` is the entry word's joins, so by the balance no
worker is joined. -/
theorem not_joined_of_wait {p : BitVec 64} {T i b : Nat} (hi : 1 ≤ i) (hT : i < T) (hpool : PoolAt r p T b)
    (hw : (wordsAt (r.s b).mem p).exited = joins (wordsAt (r.s b).mem p).entry) : ¬ JoinedH r p i b :=
  fun hj ↦ joined_blocks (J := fun j ↦ JoinedH r p j b) hpool.2 hi hT hj hw

/-- **A worker's `drain` ends before the window does**: entered at `n` joined, safe up
to the window's end `b` with `F` the pool's two words, and not joined at `b` (`not_joined_of_wait`). While `drain`
runs its steps are quiet on the words, so the worker would stay joined (`joinedH_stays`) through `b`. -/
theorem ended_before {p : BitVec 64} {i n b : Nat} {x : MachineData} {job : Job} {J' : DataMem → Prop}
    {Wc Rdc : Nat → Nat → BitVec 64 → Prop} (hlw : WordsOff r p i b) (hnb : n ≤ b) (hjn : JoinedH r p i n)
    (hsafe : SafeRd r i n (F := WordByte p) x job J' Stp Wc Rdc b) (hout : ¬ JoinedH r p i b) :
    ∃ n', n ≤ n' ∧ n' < b ∧ Ended r i x Stp n' := by
  have hstay : Lift.Quiet r i (WordByte p) n b → JoinedH r p i b := fun hq ↦ by
    have h := joinedH_stays hlw hjn (b - n) (by omega) (by rwa [Nat.add_sub_cancel' hnb])
    rwa [Nat.add_sub_cancel' hnb] at h
  rcases hsafe with ⟨⟨hq, -⟩, -⟩ | ⟨n', h1, h2, hq, -, -, -, -, t', ht', hr', hend⟩
  · exact absurd (hstay hq) hout
  · rcases Nat.lt_or_ge n' b with h | h
    · exact ⟨n', h1, h, ended_of ht' hr' hend⟩
    · exact absurd (hstay (by rwa [show n' = b by omega] at hq)) hout

end

end ProverAsm.Threads.Pool

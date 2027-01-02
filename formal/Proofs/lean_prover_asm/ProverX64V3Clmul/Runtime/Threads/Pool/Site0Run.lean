import ProverX64V3Clmul.Runtime.Threads.Pool.Wake0
import ProverX64V3Clmul.Runtime.Threads.Pool.Keep0
import ProverX64V3Clmul.Runtime.Threads.Pool.Window

/-!
# Thread 0 through a dispatch window (threads, step 2)

`site_feet`'s phase `Q` for thread 0, the dispatcher: from the moment `s` after its store to the entry word
(`QuietOpen.opens`, `open_start`) up to its entry of `drain` at `n 0`, and from the moment `e₀` at which `drain` has
ended up to the window's end `b`. Its rely there is what the others do to its view (`OthersOpen`, `OthersWait`).

- `open_start`: after the opening's store thread 0 is in `OpenPos`;
- `open_upto`, `wait_upto'`: it stays in `OpenPos` up to `drain`'s entry, in `WaitPos` up to its `out`, under its rely
  (`open_next`, `wait_next`), past the futex wake (`hwake`; `open_wake`, `Pool/Wake0.lean`);
- `wrE_after`: after a step of `drain`, the buffer names only what `drain` left (`WrE`), off the counter;
- `first_after`: the first moment from `s` of a property that holds at some moment from `s`; `n 0` chosen as thread
  0's first arrival at `drain`'s entry from `s` is `site0_q`'s `hnd`, the window's end `b` chosen as its first
  arrival at `out` from `e₀` is `hnout`;
- `wait_upto'` excludes the library's places by the site's wait code (`hIl`: no state of `I` is at a place of the
  library; `QuietWait`'s `I` does not say it, since `step1In` holds of a state where no instruction lies);
- `others_wait`, `hent_of_pool`: `site0_rely`'s `hent` from the pool's invariant: at a move that is not thread 0's
  step, thread 0 with no entry on the pool's words, an open entry word stays open (a join has room: `JoinsBounded`),
  a closed one stays, and a closed one with `exited` its joins keeps `exited` (no worker is joined, so none exits);
- `site0_q`: `site_feet`'s `hAq` for thread 0;
- `site0_apart`: `site_feet`'s `hCo`, `hCr`, `hCc` for thread 0 from the layout: the bytes it may write (`Z`)
  apart from every other thread's `KR`, from the claims' bytes and from the counter, those it may read (`Zr`) apart
  from the claims' bytes and the other threads' stacks.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Site
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

include hsys hsp in
/-- **After the opening's store to the entry word, thread 0 is in `OpenPos`**: at `m₀` it stands, on its view, at the
opening state `o` and takes its step, its buffer naming only the opening's store to `exited`. -/
theorem open_start {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {m₀ : Nat} {t : Thr MachineState}
    (ht : (r.s m₀).thr 0 = some t) (hr : t.mode = .run) (ho : view t.st ((r.s m₀).view (arch lib Call Spawn) 0) = o)
    (hl : ¬ lib t.st.pc) (hIS : IS r 0 m₀)
    (hb : BufIn r 0 m₀ (InRange (reg mc .rdi + BitVec.ofNat 64 poolExited) 8)) :
    OpenPos r priv mc J (m₀ + 1) := by
  have hs := hQ.opens
  rw [← ho] at hs
  obtain ⟨hq, l, hl', hP⟩ := own_step hsys hsp ht hr hl hs hIS
  refine ⟨_, hl', hr, hP.2, bufIn_next (hb.mono fun _ h ↦ .inl h) fun _ e he ↦ (hq.2 e he).imp id fun h y hy ↦ ?_⟩
  exact .inr (.inl (Classical.byContradiction (h y hy)))

include hsys hsp in
/-- **Thread 0 stays in `OpenPos`** from `s` up to `N`: not at `drain`'s entry before `N`, its rely at each move
not its step, and past the futex wake (`hwake`, a step of the library). -/
theorem open_upto {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {s N : Nat}
    (hs : OpenPos r priv mc J s)
    (hnd : ∀ m, s ≤ m → m < N → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel)
    (hwake : ∀ m, s ≤ m → m < N → OpenPos r priv mc J m → (∃ t, (r.s m).thr 0 = some t ∧ lib t.st.pc) →
      (¬ IS r 0 m → ORely r S T wp σ slot priv mc m) → OpenPos r priv mc J (m + 1))
    (hR : ∀ m, s ≤ m → m < N → OpenPos r priv mc J m → ¬ IS r 0 m → ORely r S T wp σ slot priv mc m) :
    ∀ m, s ≤ m → m ≤ N → OpenPos r priv mc J m := by
  intro m hsm
  induction m, hsm using Nat.le_induction with
  | base => exact fun _ ↦ hs
  | succ m hsm ih =>
    intro hmN
    have h := ih (by omega)
    by_cases hlib : ∃ t, (r.s m).thr 0 = some t ∧ lib t.st.pc
    · exact hwake m hsm (by omega) h hlib (hR m hsm (by omega) h)
    · exact open_next hsys hsp hQ h
        (fun t ht ↦ ⟨hnd m hsm (by omega) t ht, fun hl ↦ hlib ⟨t, ht, hl⟩⟩) (hR m hsm (by omega) h)

omit [Host] in
/-- **The first moment from `s` of a property `P`** that holds at some moment from `s`: it holds there and at no
moment from `s` before. Thread 0's entry of `drain` at `n 0` chosen so gives `site0_q`'s `hnd`, the window's end `b`
chosen so (its first arrival at `out` from `e₀`) gives `hnout`. -/
theorem first_after {P : Nat → Prop} {s : Nat} (h : ∃ m, s ≤ m ∧ P m) :
    ∃ n, s ≤ n ∧ P n ∧ ∀ m, s ≤ m → m < n → ¬ P m := by
  classical
  have h' : ∃ d, P (s + d) := let ⟨m, h1, h2⟩ := h; ⟨m - s, by rwa [Nat.add_sub_cancel' h1]⟩
  refine ⟨s + Nat.find h', Nat.le_add_right _ _, Nat.find_spec h', fun m h1 h2 hP ↦ ?_⟩
  exact Nat.find_min h' (m := m - s) (by omega) (by rwa [Nat.add_sub_cancel' h1])

include hsys hsp in
/-- **Thread 0 stays in `WaitPos`** from `e₀` up to `N`, not at its `out` before `N` (`hnout`), where no state of its
wait (`I`) is at a place of the library (`hIl`, the site's wait code has no call), its rely at each move not its step. -/
theorem wait_upto' {p : BitVec 64} {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop}
    {out : Int64} {I : MachineState → Prop} (hQ : QuietWait Host.exe p slot mc J out I) {E : BitVec 64 → Prop}
    {e₀ N : Nat} (he : WaitPos r I E e₀) (hIl : ∀ st, I st → ¬ lib st.pc)
    (hnout : ∀ m, e₀ ≤ m → m < N → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out)
    (hR : ∀ m, e₀ ≤ m → m < N → WaitPos r I E m → ¬ IS r 0 m →
      OthersWait p slot ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) :
    ∀ m, e₀ ≤ m → m ≤ N → WaitPos r I E m ∧
      (m < N → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out ∧ ¬ lib t.st.pc) := by
  intro m hem
  induction m, hem using Nat.le_induction with
  | base => exact fun _ ↦ ⟨he, fun hN t ht ↦ ⟨hnout e₀ (Nat.le_refl _) hN t ht, by
      obtain ⟨t', ht', -, hI, -⟩ := he
      rw [ht'] at ht; cases ht; exact fun hl ↦ hIl _ hI hl⟩⟩
  | succ m hem ih =>
    intro hmN
    have hw := wait_next hsys hsp hQ (ih (by omega)).1 ((ih (by omega)).2 (by omega))
      (hR m hem (by omega) (ih (by omega)).1)
    refine ⟨hw, fun hN t ht ↦ ⟨hnout (m + 1) (by omega) hN t ht, ?_⟩⟩
    obtain ⟨t', ht', -, hI, -⟩ := hw
    rw [ht'] at ht; cases ht; exact fun hl ↦ hIl _ hI hl

/-- **Where thread 0's `drain` returns, it is in its wait** (`QuietWait.enter`): in `OpenPos` at `drain`'s entry
`n₀`, standing there at `⟨x, drain⟩` on its view (`SiteEntry.thr`), with `x`'s RSP and RDI the sequential view's
(`hxm`), and at `e₀` at `drain`'s return (`EndsAt`, not at a stop) to `mc`'s return address (`hret`), its slots as at
the view, the counts mapped and the entry word open there. -/
theorem wait_enter {slot priv : BitVec 64 → Prop}
    {mc : MachineData} {Jo I : MachineState → Prop} {out : Int64}
    (hQw : QuietWait Host.exe (reg mc .rdi) slot mc Jo out I) {n₀ e₀ : Nat} {x : MachineData}
    {Rl : DataMem → DataMem → Prop} {J' : DataMem → Prop}
    (hpos : OpenPos r priv mc Jo n₀)
    (hx : ∃ t, (r.s n₀).thr 0 = some t ∧ Lift.At Rl t ((r.s n₀).view (arch lib Call Spawn) 0)
      ⟨x, Kraken.label! drainLabel⟩)
    (hxm : rspOf x = rspOf mc ∧ reg x .rdi = reg mc .rdi) (hret : retOf x = retOf mc)
    {t' : Thr MachineState} (ht' : (r.s e₀).thr 0 = some t') (hr' : t'.mode = .run)
    (hend : EndsAt x J' AtStop t' ((r.s e₀).view (arch lib Call Spawn) 0)) (hns : ¬ AtStop t'.st)
    (hslot : ∀ q, slot q → ((r.s e₀).view (arch lib Call Spawn) 0).get? q = mc.dmem.get? q)
    (hcnt : ∀ q, Counts (reg mc .rdi) q → (((r.s e₀).view (arch lib Call Spawn) 0).get? q).isSome)
    (hopen : ∃ k < entryClosed, WordAt ((r.s e₀).view (arch lib Call Spawn) 0)
      (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 k) :
    ∃ t, (r.s e₀).thr 0 = some t ∧ t.mode = .run ∧ I (view t.st ((r.s e₀).view (arch lib Call Spawn) 0)) := by
  obtain ⟨t, ht, -, hJ, -⟩ := hpos
  obtain ⟨t0, ht0, hv, -⟩ := hx
  obtain rfl := Option.some.inj (ht.symm.trans ht0)
  have hregs : t.st.data.regs = x.regs := congrArg (fun s : MachineState ↦ s.data.regs) hv
  have hpc : t.st.pc = Kraken.label! drainLabel := congrArg (·.pc) hv
  rcases hend with ⟨h1, h2, h3, h4, -⟩ | hs
  swap
  · exact absurd hs hns
  refine ⟨t', ht', hr', hQw.enter _ _ hJ hpc ?_ ?_ (h1.trans hret) (by rw [← hxm.1]; exact h2)
    (fun g hg ↦ (h3 g hg).trans (congrArg (·.get64 g) hregs).symm) h4 hslot hcnt hopen⟩
  · show rspOf t.st.data = rspOf mc
    rw [← hxm.1]; exact congrArg (·.get64 .rsp) hregs
  · show reg t.st.data .rdi = reg mc .rdi
    rw [← hxm.2]; exact congrArg (·.get64 .rdi) hregs

/-- **`site_feet`'s `hBq` for thread 0, from the others' footprints**: at a move `m` that is not its step, the
mover within its footprint (writes `Wr m`), where thread 0 runs (its rely is asked only there: `OpenPos` and
`WaitPos` say it runs, so `site0_q` takes the rely under that condition). In the opening (`[s, n₀)`) the mover
writes no byte of `OpenKeep` nor does the library own one after the move (`hKo`, `hLo`), the pool's, the array's,
the records' bytes and the word above the return slot are data memory after it (`hSo`), and the array changes as
`Woken` says (`hwk`: the workers' starts, Start line); in the wait (`[e₀, b)`) the mover writes no slot nor does the
library own one (`hKw`, `hLw`), the counts are data memory after it (`hSw`), and the entry word and `Waited` change
as `OthersWait` says (`hent`: the joins and exits, the pool's balance). -/
theorem site0_rely {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop} {mc : MachineData}
    (h0 : BufsOk (r.s 0)) {s n₀ e₀ b : Nat} {Wr Rd : Nat → BitVec 64 → Prop}
    (hKo : ∀ m, s ≤ m → m < n₀ → r.who m ≠ 0 → ∀ q, OpenKeep S slot priv mc q → ¬ Wr m q)
    (hLo : ∀ m, s ≤ m → m < n₀ → ∀ q, OpenKeep S slot priv mc q → ¬ Call.own (r.s (m + 1)).lib q)
    (hSo : ∀ m, s ≤ m → m < n₀ → SomeOn r (fun q ↦ InRange (reg mc .rdi) poolBytes q ∨
      InRange wp (workerBytes * T) q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨
      InRange (rspOf mc + 8#64) 8 q) (m + 1))
    (hwk : ∀ m, s ≤ m → m < n₀ → ¬ IS r 0 m → Woken T wp σ.thr ((r.s m).view (arch lib Call Spawn) 0)
      ((r.s (m + 1)).view (arch lib Call Spawn) 0))
    (hKw : ∀ m, e₀ ≤ m → m < b → r.who m ≠ 0 → ∀ q, slot q → ¬ Wr m q)
    (hLw : ∀ m, e₀ ≤ m → m < b → ∀ q, slot q → ¬ Call.own (r.s (m + 1)).lib q)
    (hSw : ∀ m, e₀ ≤ m → m < b → SomeOn r (Counts (reg mc .rdi)) (m + 1))
    (hent : ∀ m, e₀ ≤ m → m < b → ¬ IS r 0 m →
      (∀ v, WordAt ((r.s m).view (arch lib Call Spawn) 0) (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 v →
        (v < entryClosed → ∃ k < entryClosed,
          WordAt ((r.s (m + 1)).view (arch lib Call Spawn) 0) (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 k) ∧
        (entryClosed ≤ v →
          WordAt ((r.s (m + 1)).view (arch lib Call Spawn) 0) (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 v)) ∧
      ∀ j, Waited (reg mc .rdi) j ((r.s m).view (arch lib Call Spawn) 0) →
        Waited (reg mc .rdi) j ((r.s (m + 1)).view (arch lib Call Spawn) 0)) :
    ∀ m, ¬ IS r 0 m → (r.who m ≠ 0 → FootAt r (r.who m) m (Wr m) (Rd m)) →
      (∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run) →
      (s ≤ m → m < n₀ → OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc) (OpenKeep S slot priv mc)
        ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) ∧
      (e₀ ≤ m → m < b → OthersWait (reg mc .rdi) slot ((r.s m).view (arch lib Call Spawn) 0)
        ((r.s (m + 1)).view (arch lib Call Spawn) 0)) := by
  intro m hn hf ⟨t, ht, hr⟩
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · have hk := keep_feet ht hr hn hf (hKo m h1 h2) (fun _ ↦ hLo m h1 h2) h0
    exact ⟨fun q hq ↦ hk q hq, fun q hq _ ↦ (hSo m h1 h2).view 0 hq, hwk m h1 h2 hn⟩
  · have hk := keep_feet ht hr hn hf (hKw m h1 h2) (fun _ ↦ hLw m h1 h2) h0
    exact ⟨fun q hq ↦ hk q hq, fun q hq ↦ (hSw m h1 h2).view 0 hq, (hent m h1 h2 hn).1,
      (hent m h1 h2 hn).2⟩

/-- With no entry of thread 0 on the pool's words, its view and memory agree on them. -/
theorem view0_words {S : Sys MachineState DataMem Ent G} {p : BitVec 64} (h : wordEnts p (S.buf 0) = [])
    {q : BitVec 64} (hq : WordByte p q) : (S.view (arch lib Call Spawn) 0).get? q = S.mem.get? q := by
  show (List.foldl Ent.apply S.mem (S.buf 0).flatten).get? q = _
  refine Lift.get_apply_nmem _ _ _ fun hm ↦ ?_
  obtain ⟨x, hx, hxq⟩ := List.mem_map.1 hm
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
  obtain ⟨g, hg, heg⟩ := List.mem_flatten.1 he
  have := mem_wordEnts hg heg ⟨x, hxe, hxq ▸ hq⟩
  rw [h] at this; cases this

include hsys hsp in
/-- **The others' moves in a site's wait, on the pool's words in memory**: at a move that is not thread 0's step,
where the pool's invariant holds, thread 0 runs with no entry on the words and, open, the entry word has room for a
join (`hroom`, `JoinsBounded`'s): thread 0 still has none after it; an open entry word stays open, a closed one stays;
with no worker joined `exited` stays (none exits). -/
theorem others_wait {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205))) {p : BitVec 64} (hnw : NoWrap p poolBytes)
    (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T m : Nat}
    (hinv : PoolAt r p T m) (hT : Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (hwork : 1 ≤ r.who m → Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → WStep k r p (r.who m) m)
    (hlw : ∀ i, 1 ≤ i → i < T → WordsOff r p i (m + 1)) (h0 : ¬ IS r 0 m) (hlive : (r.s m).thr 0 ≠ none)
    (hw0 : wordEnts p ((r.s m).buf 0) = [])
    (hroom : ¬ Closed (wordsAt (r.s m).mem p).entry → (wordsAt (r.s m).mem p).entry + 1 < closedBit) :
    wordEnts p ((r.s (m + 1)).buf 0) = [] ∧
      (¬ Closed (wordsAt (r.s m).mem p).entry → ¬ Closed (wordsAt (r.s (m + 1)).mem p).entry) ∧
      (Closed (wordsAt (r.s m).mem p).entry →
        (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry) ∧
      (joinedAny (fun j ↦ JoinedH r p j m) T = 0 →
        (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited) := by
  rcases r.next m with hst | hfl | ⟨-, -, he⟩
  · have hw : r.who m ≠ 0 := fun h ↦ h0 ⟨h, h ▸ hst⟩
    have hb' : wordEnts p ((r.s (m + 1)).buf 0) = [] := by
      rw [(step_other hst (Ne.symm hw) hlive).2]; exact hw0
    rcases hwork (by omega) hst with hqt | ⟨t, ht, hr, hpc, hb, hcx, hax, -⟩ | ⟨t, ht, hr, hpc, hb, hn⟩
    · obtain ⟨he, hx⟩ := wordsSame_of_quietAt hst hqt (hlw _ (by omega) (hT hst) (m + 1) · le_rfl)
      exact ⟨hb', fun h ↦ by rw [he]; exact h, fun _ ↦ he, fun _ ↦ hx⟩
    · obtain ⟨-, -, -, -, -, ⟨-, hrax, he, he'⟩ | ⟨-, hmem⟩⟩ :=
        join_step hsys hsp hp ht hr hpc hl201 hb hnw (hmapE m) hcx hst
      · have hopen : ¬ Closed (wordsAt (r.s m).mem p).entry := by unfold Closed closedBit; omega
        have := hroom hopen
        exact ⟨hb', fun _ ↦ by unfold Closed; omega, fun h ↦ absurd h hopen, fun _ ↦ he'⟩
      · exact ⟨hb', fun h ↦ by simp only [wordsAt, hmem]; exact h, fun _ ↦ by simp only [wordsAt, hmem],
          fun _ ↦ by simp only [wordsAt, hmem]⟩
    · obtain ⟨-, -, he, -⟩ := exit_step hsys hsp hp ht hr hpc hl205 hb hnw (hmapX m)
        (exited_lt (by omega) (hT hst) hn hinv) hst
      exact ⟨hb', fun h ↦ by rw [he]; exact h, fun _ ↦ he,
        fun hz ↦ absurd hn (not_joined_of_zero (J := fun j ↦ JoinedH r p j m) hz (by omega) (hT hst))⟩
  · obtain ⟨-, ⟨hw', he, hx⟩ | ⟨e, B, h1, -, -⟩⟩ := flush_words hinv.1 hfl
    · exact ⟨by rw [hw']; exact hw0, fun h ↦ by rw [he]; exact h, fun _ ↦ he, fun _ ↦ hx⟩
    · rw [hw0] at h1; cases h1
  · exact ⟨by rw [he]; exact hw0, fun h ↦ by rw [he]; exact h, fun _ ↦ by rw [he], fun _ ↦ by rw [he]⟩

include hsys hsp in
/-- **`site0_rely`'s `hent` from the pool's invariant** (`others_wait` on thread 0's view, which agrees with memory on
the pool's words while thread 0 has no entry on them): at a move that is not thread 0's step, an open entry word stays
open, a closed one stays, and `Waited` stays. -/
theorem hent_of_pool {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) {p : BitVec 64}
    (hnw : NoWrap p poolBytes) (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T m : Nat} (hinv : PoolAt r p T m)
    (hT : Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (hwork : 1 ≤ r.who m → Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → WStep k r p (r.who m) m)
    (hlw : ∀ i, 1 ≤ i → i < T → WordsOff r p i (m + 1)) (h0 : ¬ IS r 0 m) (hlive : (r.s m).thr 0 ≠ none)
    (hw0 : wordEnts p ((r.s m).buf 0) = [])
    (hroom : ¬ Closed (wordsAt (r.s m).mem p).entry → (wordsAt (r.s m).mem p).entry + 1 < closedBit) :
    (∀ v, WordAt ((r.s m).view (arch lib Call Spawn) 0) (p + BitVec.ofNat 64 poolEntry) 8 v →
      (v < entryClosed → ∃ k < entryClosed,
        WordAt ((r.s (m + 1)).view (arch lib Call Spawn) 0) (p + BitVec.ofNat 64 poolEntry) 8 k) ∧
      (entryClosed ≤ v →
        WordAt ((r.s (m + 1)).view (arch lib Call Spawn) 0) (p + BitVec.ofNat 64 poolEntry) 8 v)) ∧
    ∀ j, Waited p j ((r.s m).view (arch lib Call Spawn) 0) →
      Waited p j ((r.s (m + 1)).view (arch lib Call Spawn) 0) := by
  obtain ⟨hw1, ho, hc, hx⟩ :=
    others_wait hsys hsp hp hl201 hl205 hnw hmapE hmapX hinv hT hwork hlw h0 hlive hw0 hroom
  have eE : p + BitVec.ofNat 64 poolEntry = entryAt p := rfl
  have eX : p + BitVec.ofNat 64 poolExited = exitedAt p := rfl
  -- on the pool's words, the view is memory
  have toMem : ∀ n, wordEnts p ((r.s n).buf 0) = [] → ∀ a, (∀ i < 8, WordByte p (a + BitVec.ofNat 64 i)) →
      ∀ v, (WordAt ((r.s n).view (arch lib Call Spawn) 0) a 8 v ↔ WordAt (r.s n).mem a 8 v) := fun n hn a ha v ↦
    ⟨wordAt_congr fun i hi ↦ (view0_words hn (ha i hi)).symm, wordAt_congr fun i hi ↦ view0_words hn (ha i hi)⟩
  have hE : ∀ i < 8, WordByte p (entryAt p + BitVec.ofNat 64 i) := fun i hi ↦ .inl (in_lt hi (by decide))
  have hX : ∀ i < 8, WordByte p (exitedAt p + BitVec.ofNat 64 i) := fun i hi ↦ .inr (in_lt hi (by decide))
  have hEm : WordAt (r.s m).mem (entryAt p) 8 (wordsAt (r.s m).mem p).entry := ⟨hmapE m, rfl⟩
  have hEm' : WordAt (r.s (m + 1)).mem (entryAt p) 8 (wordsAt (r.s (m + 1)).mem p).entry := ⟨hmapE (m + 1), rfl⟩
  have hXm' : WordAt (r.s (m + 1)).mem (exitedAt p) 8 (wordsAt (r.s (m + 1)).mem p).exited := ⟨hmapX (m + 1), rfl⟩
  rw [eE]
  refine ⟨fun v hv ↦ ?_, fun j ⟨hj1, hj2⟩ ↦ ?_⟩
  · have hv' : (wordsAt (r.s m).mem p).entry = v := ((toMem m hw0 _ hE v).1 hv).2
    refine ⟨fun hlt ↦ ⟨_, ?_, (toMem (m + 1) hw1 _ hE _).2 hEm'⟩, fun hle ↦ ?_⟩
    · have := ho (by unfold Closed closedBit; unfold entryClosed at hlt; omega)
      unfold Closed closedBit at this; unfold entryClosed; omega
    · have he := hc (by unfold Closed closedBit; unfold entryClosed at hle; omega)
      refine (toMem (m + 1) hw1 _ hE _).2 ?_
      rw [← hv', ← he]; exact hEm'
  · rw [eE] at hj1; rw [eX] at hj2
    have h1 : (wordsAt (r.s m).mem p).entry = entryClosed + j := ((toMem m hw0 _ hE _).1 hj1).2
    have h2 : (wordsAt (r.s m).mem p).exited = j := ((toMem m hw0 _ hX _).1 hj2).2
    have hcl : Closed (wordsAt (r.s m).mem p).entry := by unfold Closed closedBit; unfold entryClosed at h1; omega
    have hz : joinedAny (fun j ↦ JoinedH r p j m) T = 0 := by
      rcases hinv.2 with hbal | ⟨-, hz⟩
      · unfold Balance joins closedBit at hbal; rw [h1, h2] at hbal; unfold entryClosed at hbal; omega
      · exact hz
    refine ⟨(toMem (m + 1) hw1 _ hE _).2 ?_, (toMem (m + 1) hw1 _ hX _).2 ?_⟩
    · rw [← h1, ← hc hcl]; exact hEm'
    · rw [← h2, ← hx hz]; exact hXm'

/-- **After a step of `drain`, the buffer names only what `drain` left**: a thread within `WrD` at `m` (in `drain`
since `n`) names at `m + 1` only `WrE`, no byte of the counter, which `drain` writes only by its `lock xadd`s. -/
theorem wrE_after {j n m : Nat} {x : MachineData} {W : Claim → BitVec 64 → Prop} {S wk : Nat}
    {B Rd : BitVec 64 → Prop} (hf : FootAt r j m (WrD r j n x W S wk B m) Rd)
    (hB : ∀ q, B q → ¬ InRange (ctrAt x) 8 q)
    (hc : ∀ q, WrAt r j n x (siteW x W S wk) m q → InRange (ctrAt x) 8 q → ∃ v b, XaddAt r j m (ctrAt x) v b)
    (hnm : n ≤ m) : BufIn r j (m + 1) (WrE r j n x W S wk B (m + 1)) := by
  have h1 := (ctr_off hf fun q hq hw ↦ by
    rcases hw with hb | hw | ⟨-, -, -, -, hnc⟩
    · exact absurd hq (hB q hb)
    · exact hc q hw hq
    · exact absurd hq hnc).2
  have h2 : BufIn r j (m + 1) (WrD r j n x W S wk B m) := bufIn_next hf.buf fun hIS e he ↦
    ((hf.wr hIS).2 e he).imp id fun h y hy ↦ Classical.byContradiction (h y hy)
  intro e he y hy
  rcases h2 e he y hy with hb | hw | ⟨m', h1', h2', h3', h4'⟩
  · exact .inl hb
  · exact .inr ⟨m, hnm, Nat.lt_succ_self m, hw, h1 e he y hy⟩
  · exact .inr ⟨m', h1', by omega, h3', h4'⟩

theorem WrE.mono {j n m m' : Nat} {x : MachineData} {W : Claim → BitVec 64 → Prop} {S wk : Nat}
    {B : BitVec 64 → Prop} (hm : m ≤ m') {q : BitVec 64} (h : WrE r j n x W S wk B m q) :
    WrE r j n x W S wk B m' q :=
  h.imp id fun ⟨k, h1, h2, h3, h4⟩ ↦ ⟨k, h1, by omega, h3, h4⟩

variable {th : Nat → Nat} {X : Nat → MachineData} {job : Job} {J R : BitVec 64 → Prop}
  {W : Claim → BitVec 64 → Prop} {cell : Nat → BitVec 64} {S : Nat} {ctr : BitVec 64} {wk : Nat → Nat}

/-- **`site_feet`'s `hCo`, `hCr` and `hCc` for thread 0, from the layout**: what it writes at any move lies in
`Z`, apart from the `KR` of every drain of another thread, from every claim's bytes and from the counter; what it
reads lies in `Zr`, apart from every claim's bytes and from the other threads' drains' stacks (`Own`). -/
theorem site0_apart {D : Nat → Prop} {n : Nat → Nat} {b : Nat} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {Z Zr : BitVec 64 → Prop} (hWZ : ∀ m q, Wo 0 m q → Z q) (hRZ : ∀ m q, Ro 0 m q → Zr q)
    (hZK : ∀ i q, D i → th i ≠ 0 → Z q → ¬ KR (X i) job R (cell i) S q) (hZW : ∀ c q, Z q → ¬ W c q)
    (hZc : ∀ q, Z q → ¬ InRange ctr 8 q) (hRW : ∀ c q, Zr q → ¬ W c q)
    (hRO : ∀ i q, D i → th i ≠ 0 → Zr q → ¬ Own (X i) S q) :
    (∀ i m, KpD D n b i m → 0 ≠ th i → ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo 0 m q) ∧
    (∀ i m, KpD D n b i m → 0 ≠ th i → ∀ q, SW r (th i) (n i) (X i) W S (wk i) m q → ¬ Ro 0 m q) ∧
    (∀ m q, InRange ctr 8 q → ¬ Wo 0 m q) := by
  refine ⟨fun i m hi h0i q hK hw ↦ ?_, ?_, fun m q hq hw ↦ hZc q (hWZ m q hw) hq⟩
  · exact kc_apart (P := Z) (fun q hq ↦ hZK i q hi.1 (Ne.symm h0i) hq) (fun c q hq ↦ hZW c q hq) q hK (hWZ m q hw)
  · rintro i m hi h0i q ⟨_, _, _, _, -, -, -, -, hs⟩ hro
    rcases hs with h | h
    · exact hRW _ q (hRZ m q hro) h
    · exact hRO i q hi.1 (Ne.symm h0i) (hRZ m q hro) h

/-- **`site0_rely`'s `hKo` and `hKw`, from the layout**: bytes `Z` (the opening's `OpenKeep`, the wait's slots) that
no other thread writes at the site's footprints (`WrS`): apart from a worker's own footprint out of `drain` (`hWo`),
from the entry buffer of another thread's drain (`hB`), from its stack (`Own`, `hOwn`: `drain`'s frame lies in it),
from every claim's bytes (`hW`) and from the counter (`hc`). -/
theorem others_apart (hl : DispLay th X job J R W cell S ctr) {In Kp : Nat → Nat → Prop} {n : Nat → Nat}
    {B : Nat → BitVec 64 → Prop} {Wo : Nat → Nat → BitVec 64 → Prop} {Z : BitVec 64 → Prop}
    (hWo : ∀ j m q, j ≠ 0 → Wo j m q → ¬ Z q) (hB : ∀ u q, th u ≠ 0 → B u q → ¬ Z q)
    (hOwn : ∀ u q, th u ≠ 0 → Own (X u) S q → ¬ Z q) (hW : ∀ c q, W c q → ¬ Z q) (hc : ∀ q, InRange ctr 8 q → ¬ Z q)
    {j m : Nat} (hj : j ≠ 0) {q : BitVec 64} (hZ : Z q) : ¬ WrS r In Kp th n X W S wk B Wo j m q := by
  have hwa : ∀ u n' m', th u ≠ 0 → ¬ WrAt r (th u) n' (X u) (siteW (X u) W S (wk u)) m' q := by
    rintro u n' m' hu (hf | ⟨hq, -⟩ | ⟨m₀, v, b₀, w, -, -, -, -, hsw⟩)
    · exact hOwn u q hu (own_fr (hl.geo u) hf) hZ
    · exact hc q (hl.ctrX u ▸ hq) hZ
    · unfold siteW at hsw
      rcases hsw with hs | ho
      · exact hW _ q hs hZ
      · exact hOwn u q hu ho hZ
  rintro (⟨u, hu, -, hb | hw | ⟨_, _, _, hw, -⟩⟩ | ⟨-, hw | ⟨u, hu, -, hb | ⟨_, _, _, hw, -⟩⟩⟩)
  · exact hB u q (by rw [hu]; exact hj) hb hZ
  · exact hwa u _ _ (by rw [hu]; exact hj) (by rw [hu]; exact hw)
  · exact hwa u _ _ (by rw [hu]; exact hj) (by rw [hu]; exact hw)
  · exact hWo j m q hj hw hZ
  · exact hB u q (by rw [hu]; exact hj) hb hZ
  · exact hwa u _ _ (by rw [hu]; exact hj) (by rw [hu]; exact hw)

include hsys hsp in
/-- **Where thread 0 stands in its phase `Q 0`**, its rely holding at its moves below `M` and the others'
footprints below `m < M` given: in the opening (`[s, n 0)`) in `OpenPos`; in the wait (`[e₀, b)`) in `WaitPos`, its
buffer naming what its `drain` left (`WrE` at `e₀`), neither at its `out` nor at a place of the library. The
premises are `site0_q`'s but its footprint's. -/
theorem site0_pos (hl : DispLay th X job J R W cell S ctr) {rt : Runtime} {off : BitVec 64}
    (hFx : FutexCalls rt Call off)
    (hsps : ∀ tb g st g' st' o, Spawn tb g st g' st' o → st.pc ≠ Kraken.label! "syscall") {Ss T : Nat}
    {wp : BitVec 64} {σ : RtState}
    {slot priv : BitVec 64 → Prop} {o : MachineState} {mc : MachineData} {Jo I : MachineState → Prop}
    {μ : MachineState → Nat} {out : Int64} (hQo : QuietOpen Host.exe rt Ss T wp σ slot priv o mc Jo μ)
    (hQw : QuietWait Host.exe (reg mc .rdi) slot mc Jo out I) (hoff : SeqOffLib.Open lib rt Ss mc Jo μ)
    {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop} {a b s e₀ : Nat}
    (hD0 : D 0) (hth0 : th 0 = 0) (h0u : ∀ u, D u → th u = 0 → u = 0) (hBc : ∀ q, B 0 q → ¬ InRange ctr 8 q)
    (has : a ≤ s) (hsn : s ≤ n 0) (hne : n 0 < e₀)
    (hs : OpenPos r priv mc Jo s)
    (hQ0 : ∀ m, Q 0 m ↔ (s ≤ m ∧ m < n 0) ∨ (e₀ ≤ m ∧ m < b))
    (hRq : ∀ m d d', Rq 0 m d d' → (∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run) →
      (e₀ ≤ m → m < b → BufIn r 0 m (WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) e₀)) →
      (s ≤ m → m < n 0 → OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc)
      (OpenKeep Ss slot priv mc) d d') ∧ (e₀ ≤ m → m < b → OthersWait (reg mc .rdi) slot d d'))
    (hnd : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel)
    (hown : ∀ g q, OpenKeep Ss slot priv mc q ∨ InRange (reg mc .rdi) poolBytes q ∨
      InRange wp (workerBytes * T) q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨
      InRange (rspOf mc + 8#64) 8 q → ¬ Call.own g q)
    (hstk : ∀ g q, scratch mc rt.budget q → ¬ Call.own g q)
    (herr : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → ∀ q, InRange (t.tb + off) 4 q →
      ¬ OpenKeep Ss slot priv mc q ∧ ¬ InRange wp (workerBytes * T) q)
    (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n')
    {Rl : DataMem → DataMem → Prop} {J' : DataMem → Prop}
    (hx : ∃ t, (r.s (n 0)).thr 0 = some t ∧ Lift.At Rl t ((r.s (n 0)).view (arch lib Call Spawn) 0)
      ⟨X 0, Kraken.label! drainLabel⟩)
    (hxm : rspOf (X 0) = rspOf mc ∧ reg (X 0) .rdi = reg mc .rdi) (hret : retOf (X 0) = retOf mc)
    (hend : ∃ t', (r.s e₀).thr 0 = some t' ∧ t'.mode = .run ∧
      EndsAt (X 0) J' AtStop t' ((r.s e₀).view (arch lib Call Spawn) 0) ∧ ¬ AtStop t'.st)
    (hslot : ∀ q, slot q → ((r.s e₀).view (arch lib Call Spawn) 0).get? q = mc.dmem.get? q)
    (hcnt : ∀ q, Counts (reg mc .rdi) q → (((r.s e₀).view (arch lib Call Spawn) 0).get? q).isSome)
    (hopen : ∃ k < entryClosed, WordAt ((r.s e₀).view (arch lib Call Spawn) 0)
      (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 k)
    (hIl : ∀ st, I st → ¬ lib st.pc)
    (hnout : ∀ m, e₀ ≤ m → m < b → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out) :
    ∀ M, (∀ m, m < M → Q 0 m → ¬ IS r 0 m →
        Rq 0 m ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j' m')) → Q 0 m →
        (s ≤ m ∧ m < n 0 ∧ OpenPos r priv mc Jo m) ∨
        (e₀ ≤ m ∧ m < b ∧ WaitPos r I (WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) e₀) m ∧
          ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out ∧ ¬ lib t.st.pc) := by
  intro M hR m hmM hF hq
  -- the opening's rely below `m'`, from `Rq`
  have hRo : ∀ m', m' ≤ m → ∀ m'', s ≤ m'' → m'' < m' → m'' < n 0 → OpenPos r priv mc Jo m'' →
      ¬ IS r 0 m'' → ORely r Ss T wp σ slot priv mc m'' := fun m' hm' m'' g1 g2 g3 hp hn ↦
    (hRq m'' _ _ (hR m'' (by omega) ((hQ0 m'').2 (.inl ⟨g1, g3⟩)) hn)
      (hp.imp fun _ h ↦ ⟨h.1, h.2.1⟩) fun h _ ↦ absurd h (by omega)).1 g1 g3
  have hwake : ∀ m', s ≤ m' → m' < n 0 → OpenPos r priv mc Jo m' →
      (∃ t, (r.s m').thr 0 = some t ∧ lib t.st.pc) →
      (¬ IS r 0 m' → ORely r Ss T wp σ slot priv mc m') → OpenPos r priv mc Jo (m' + 1) :=
    fun m' g1 g2 hp hlt hr ↦ (open_wake hsys hQo hFx hoff hsps hown hstk (Wo := fun _ ↦ True)
      (Ro := fun _ ↦ True) hp hlt (hnd m' g1 g2) (herr m' g1 g2) hr (fun _ _ _ ↦ trivial)
      (fun _ _ _ _ ↦ trivial) fun _ _ _ _ ↦ trivial).2
  rcases (hQ0 m).1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2, open_upto hsys hsp hQo hs (fun m' g1 g2 ↦ hnd m' g1 (by omega))
      (fun m' g1 g2 ↦ hwake m' g1 (by omega)) (fun m' g1 g2 ↦ hRo m (Nat.le_refl m) m' g1 g2 (by omega)) m h1
      (Nat.le_refl m)⟩
  · -- the wait: thread 0's buffer at `e₀` from its last move in `drain`
    have hin : InD r D th n X AtStop b 0 (e₀ - 1) :=
      ⟨hD0, by omega, by omega, fun n' g1 g2 ↦ by rw [hth0]; exact hnE n' g1 (by omega)⟩
    have hfd : FootAt r 0 (e₀ - 1) (WrD r 0 (n 0) (X 0) W S (wk 0) (B 0) (e₀ - 1)) (fun _ ↦ True) :=
      (hF 0 (e₀ - 1) (by omega) (by omega)).mono
        (fun q h ↦ h.elim (fun ⟨u, hu, hu', h⟩ ↦ by obtain rfl := h0u u hu'.1 hu; exact h)
          fun h ↦ absurd hin (h.1 0 hth0)) fun _ _ ↦ trivial
    have hb := wrE_after hfd (fun q hq ↦ by rw [hl.ctrX 0]; exact hBc q hq)
      (fun q hw hq ↦ wrAt_ctr hl hw hq) (by omega)
    rw [show e₀ - 1 + 1 = e₀ by omega] at hb
    -- thread 0 at `drain`'s entry, in `OpenPos`, so in its wait where `drain` returns
    have hpos0 := open_upto hsys hsp hQo hs (fun m' g1 g2 ↦ hnd m' g1 g2)
      (fun m' g1 g2 ↦ hwake m' g1 g2) (fun m' g1 g2 ↦ hRo m (Nat.le_refl m) m' g1 (by omega) g2) (n 0) hsn
      (Nat.le_refl _)
    obtain ⟨t', ht', hr', he, hns⟩ := hend
    obtain ⟨t, ht, hr, hIt⟩ := wait_enter hQw hpos0 hx hxm hret ht' hr' he hns hslot hcnt hopen
    obtain ⟨hpos, hpc⟩ := wait_upto' hsys hsp hQw (E := WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) e₀) (N := m + 1)
      ⟨t, ht, hr, hIt, hb⟩ hIl (fun m' g1 g2 ↦ hnout m' g1 (by omega)) (fun m' g1 g2 hp hn ↦
        (hRq m' _ _ (hR m' (by omega) ((hQ0 m').2 (.inr ⟨g1, by omega⟩)) hn)
          (hp.imp fun _ h ↦ ⟨h.1, h.2.1⟩) fun _ _ ↦ let ⟨_, _, _, _, hb⟩ := hp; hb).2 g1 (by omega)) m h1 (by omega)
    exact .inr ⟨h1, h2, hpos, hpc (Nat.lt_succ_self m)⟩

include hsys hsp in
/-- **`site_feet`'s `hAq` for thread 0.** Its phase `Q 0`: from `s` (after the opening's store, `OpenPos`) up to
its entry of `drain` at `n 0` (`hnd`: not there before), and from `e₀`, where `drain` has first ended (`hnE`; thread
0 stands there in `QuietWait`'s `I`: `hI`), up to the window's end `b`, before which it is not at its `out` (`hnout`;
`b` its first arrival there, `first_after`), where no state of its wait is at a place of the library (`hIl`).
Its rely `Rq 0` there is `OthersOpen` and `OthersWait` of its views (`hRq`), asked where thread 0 runs and, in the
wait, its buffer names only `WrE` (so, `WrE` apart from the pool's words, it has no entry on them: `wordEnts_nil`,
`hent_of_pool`'s `hw0`). It writes within `Wo 0` (`OpenW` in the
opening, the entry word in the wait: `hWo`, `hWw`) and reads within `Ro 0` (`OpenRd`, the futex's, its slots and
the pool's counts: `hRo`, `hRk`, `hRw`); at the futex wake (`open_wake`) it writes the call's stack and its `errno`
word (`hWk`), which are none of the pool's, the array's or the records' bytes, nor the library's (`hown`, `hstk`,
`herr`). In the wait its buffer names what its `drain` left (`WrE`, from its footprint at the last move of `drain`).
Thread 0's drain is the dispatch's drain `0` (`hth0`), its only one (`h0u`). The conclusion is `site_feet`'s `hAq` at
a phase `Q` of thread 0 alone (`hQj`). -/
theorem site0_q (hl : DispLay th X job J R W cell S ctr) {rt : Runtime} {off : BitVec 64} (hFx : FutexCalls rt Call off)
    (hsps : ∀ tb g st g' st' o, Spawn tb g st g' st' o → st.pc ≠ Kraken.label! "syscall") {Ss T : Nat}
    {wp : BitVec 64} {σ : RtState}
    {slot priv : BitVec 64 → Prop} {o : MachineState} {mc : MachineData} {Jo I : MachineState → Prop}
    {μ : MachineState → Nat} {out : Int64} (hQo : QuietOpen Host.exe rt Ss T wp σ slot priv o mc Jo μ)
    (hQw : QuietWait Host.exe (reg mc .rdi) slot mc Jo out I) (hoff : SeqOffLib.Open lib rt Ss mc Jo μ)
    {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop} {a b s e₀ : Nat}
    (hD0 : D 0) (hth0 : th 0 = 0) (h0u : ∀ u, D u → th u = 0 → u = 0) (hBc : ∀ q, B 0 q → ¬ InRange ctr 8 q)
    (has : a ≤ s) (hsn : s ≤ n 0) (hne : n 0 < e₀)
    (hs : OpenPos r priv mc Jo s)
    (hQj : ∀ j m, Q j m → j = 0) (hQ0 : ∀ m, Q 0 m ↔ (s ≤ m ∧ m < n 0) ∨ (e₀ ≤ m ∧ m < b))
    (hRq : ∀ m d d', Rq 0 m d d' → (∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run) →
      (e₀ ≤ m → m < b → BufIn r 0 m (WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) e₀)) →
      (s ≤ m → m < n 0 → OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc)
      (OpenKeep Ss slot priv mc) d d') ∧ (e₀ ≤ m → m < b → OthersWait (reg mc .rdi) slot d d'))
    (hnd : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel)
    (hown : ∀ g q, OpenKeep Ss slot priv mc q ∨ InRange (reg mc .rdi) poolBytes q ∨
      InRange wp (workerBytes * T) q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨
      InRange (rspOf mc + 8#64) 8 q → ¬ Call.own g q)
    (hstk : ∀ g q, scratch mc rt.budget q → ¬ Call.own g q)
    (herr : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → ∀ q, InRange (t.tb + off) 4 q →
      ¬ OpenKeep Ss slot priv mc q ∧ ¬ InRange wp (workerBytes * T) q)
    (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n')
    {Rl : DataMem → DataMem → Prop} {J' : DataMem → Prop}
    (hx : ∃ t, (r.s (n 0)).thr 0 = some t ∧ Lift.At Rl t ((r.s (n 0)).view (arch lib Call Spawn) 0)
      ⟨X 0, Kraken.label! drainLabel⟩)
    (hxm : rspOf (X 0) = rspOf mc ∧ reg (X 0) .rdi = reg mc .rdi) (hret : retOf (X 0) = retOf mc)
    (hend : ∃ t', (r.s e₀).thr 0 = some t' ∧ t'.mode = .run ∧
      EndsAt (X 0) J' AtStop t' ((r.s e₀).view (arch lib Call Spawn) 0) ∧ ¬ AtStop t'.st)
    (hslot : ∀ q, slot q → ((r.s e₀).view (arch lib Call Spawn) 0).get? q = mc.dmem.get? q)
    (hcnt : ∀ q, Counts (reg mc .rdi) q → (((r.s e₀).view (arch lib Call Spawn) 0).get? q).isSome)
    (hopen : ∃ k < entryClosed, WordAt ((r.s e₀).view (arch lib Call Spawn) 0)
      (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 k)
    (hIl : ∀ st, I st → ¬ lib st.pc)
    (hnout : ∀ m, e₀ ≤ m → m < b → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out)
    (hWo : ∀ m, s ≤ m → m < n 0 → ∀ q, OpenW r T wp priv mc a m q → Wo 0 m q)
    (hWw : ∀ m, e₀ ≤ m → m < b → ∀ q, InRange (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 q → Wo 0 m q)
    (hWk : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → ∀ q,
      libWr rt (fun _ ↦ InRange (t.tb + off) 4) (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data q → Wo 0 m q)
    (hRo : ∀ m, s ≤ m → m < n 0 → ∀ q, OpenRd T wp slot priv mc ((r.s m).view (arch lib Call Spawn) 0) q →
      Ro 0 m q)
    (hRk : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → ∀ q,
      libRd rt futexRd (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data q → Ro 0 m q)
    (hRw : ∀ m, e₀ ≤ m → m < b → ∀ q, slot q ∨ Counts (reg mc .rdi) q → Ro 0 m q) :
    ∀ j M, (∀ m, m < M → Q j m → ¬ IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨
          ∃ u, th u = j ∧ KpD D n b u m ∧ WrE r j (n u) (X u) W S (wk u) (B u) m q) (Ro j m) := by
  intro j M hR m hmM hF hq
  obtain rfl := hQj j m hq
  rcases site0_pos hsys hsp hl hFx hsps hQo hQw hoff hD0 hth0 h0u hBc has hsn hne hs hQ0 hRq hnd hown hstk herr hnE
      hx hxm hret hend hslot hcnt hopen hIl hnout M hR m hmM hF hq with ⟨h1, h2, hpos⟩ | ⟨h1, h2, hpos, hpc⟩
  · -- the opening: thread 0 in `OpenPos` at `m`
    by_cases hlt : ∃ t, (r.s m).thr 0 = some t ∧ lib t.st.pc
    · exact (open_wake hsys hQo hFx hoff hsps hown hstk hpos hlt (hnd m h1 h2) (herr m h1 h2)
        (fun hn ↦ (hRq m _ _ (hR m hmM hq hn) (hpos.imp fun _ h ↦ ⟨h.1, h.2.1⟩)
          fun h _ ↦ absurd h (by omega)).1 h1 h2)
        (fun _ q h ↦ .inl (hWo m h1 h2 q (h.openW (by omega))))
        (fun t ht q h ↦ .inl (hWk m h1 h2 t ht q h)) (hRk m h1 h2)).1
    · exact (openPos_foot hsys hsp hQo (by omega) hpos fun t ht ↦ ⟨hnd m h1 h2 t ht, fun hl ↦ hlt ⟨t, ht, hl⟩⟩).mono
        (fun q h ↦ .inl (hWo m h1 h2 q h)) fun q h ↦ hRo m h1 h2 q h
  · -- the wait
    exact (waitPos_foot hsys hsp hQw hpos hpc).mono
      (fun q h ↦ h.elim (fun h ↦ .inr ⟨0, hth0, ⟨hD0, by omega, h2⟩, h.mono h1⟩) fun h ↦ .inl (hWw m h1 h2 q h))
      fun q h ↦ hRw m h1 h2 q h

include hsys hsp in
/-- **`site_feet`'s `hsiteQ`: thread 0's steps in its phase `Q 0` keep the pool's invariant and change the entry word
only to a closed one** (`Keep0At`; `site0_pos`: where it stands). In the opening a step of the walk (`keep0_open`:
what it writes is `priv`, its return slot, the generation or a started worker's parker word, none of the pool's
words: `hWa`, `hWk`), or the futex wake (its footprint: the call's stack and its `errno` word, none of the words:
`hWl`); in the wait a step of the walk (`keep0_wait`: what its `drain` left apart from the words, `hE`). The words are
none of the library's (`hlw`). -/
theorem site0_keep (hl : DispLay th X job J R W cell S ctr) {rt : Runtime} {off : BitVec 64}
    (hFx : FutexCalls rt Call off)
    (hsps : ∀ tb g st g' st' o, Spawn tb g st g' st' o → st.pc ≠ Kraken.label! "syscall") {Ss T : Nat}
    {wp : BitVec 64} {σ : RtState}
    {slot priv : BitVec 64 → Prop} {o : MachineState} {mc : MachineData} {Jo I : MachineState → Prop}
    {μ : MachineState → Nat} {out : Int64} (hQo : QuietOpen Host.exe rt Ss T wp σ slot priv o mc Jo μ)
    (hQw : QuietWait Host.exe (reg mc .rdi) slot mc Jo out I) (hoff : SeqOffLib.Open lib rt Ss mc Jo μ)
    {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop} {a b s e₀ : Nat}
    (hD0 : D 0) (hth0 : th 0 = 0) (h0u : ∀ u, D u → th u = 0 → u = 0) (hBc : ∀ q, B 0 q → ¬ InRange ctr 8 q)
    (has : a ≤ s) (hsn : s ≤ n 0) (hne : n 0 < e₀)
    (hs : OpenPos r priv mc Jo s)
    (hQ0 : ∀ m, Q 0 m ↔ (s ≤ m ∧ m < n 0) ∨ (e₀ ≤ m ∧ m < b))
    (hRq : ∀ m d d', Rq 0 m d d' → (∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run) →
      (e₀ ≤ m → m < b → BufIn r 0 m (WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) e₀)) →
      (s ≤ m → m < n 0 → OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc)
      (OpenKeep Ss slot priv mc) d d') ∧ (e₀ ≤ m → m < b → OthersWait (reg mc .rdi) slot d d'))
    (hnd : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel)
    (hown : ∀ g q, OpenKeep Ss slot priv mc q ∨ InRange (reg mc .rdi) poolBytes q ∨
      InRange wp (workerBytes * T) q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨
      InRange (rspOf mc + 8#64) 8 q → ¬ Call.own g q)
    (hstk : ∀ g q, scratch mc rt.budget q → ¬ Call.own g q)
    (herr : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → ∀ q, InRange (t.tb + off) 4 q →
      ¬ OpenKeep Ss slot priv mc q ∧ ¬ InRange wp (workerBytes * T) q)
    (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n')
    {Rl : DataMem → DataMem → Prop} {J' : DataMem → Prop}
    (hx : ∃ t, (r.s (n 0)).thr 0 = some t ∧ Lift.At Rl t ((r.s (n 0)).view (arch lib Call Spawn) 0)
      ⟨X 0, Kraken.label! drainLabel⟩)
    (hxm : rspOf (X 0) = rspOf mc ∧ reg (X 0) .rdi = reg mc .rdi) (hret : retOf (X 0) = retOf mc)
    (hend : ∃ t', (r.s e₀).thr 0 = some t' ∧ t'.mode = .run ∧
      EndsAt (X 0) J' AtStop t' ((r.s e₀).view (arch lib Call Spawn) 0) ∧ ¬ AtStop t'.st)
    (hslot : ∀ q, slot q → ((r.s e₀).view (arch lib Call Spawn) 0).get? q = mc.dmem.get? q)
    (hcnt : ∀ q, Counts (reg mc .rdi) q → (((r.s e₀).view (arch lib Call Spawn) 0).get? q).isSome)
    (hopen : ∃ k < entryClosed, WordAt ((r.s e₀).view (arch lib Call Spawn) 0)
      (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 k)
    (hIl : ∀ st, I st → ¬ lib st.pc)
    (hnout : ∀ m, e₀ ≤ m → m < b → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out)
    -- the words: none of the library's, apart from what thread 0 writes
    (hlw : ∀ k q, WordByte (reg mc .rdi) q → ¬ Call.own (r.s (k + 1)).lib q)
    (hmapE : ∀ k, Mapped (r.s k).mem (entryAt (reg mc .rdi)) 8)
    (hWa : ∀ q, priv q ∨ InRange (rspOf mc) 8 q ∨ InRange (reg mc .rdi) 8 q → ¬ WordByte (reg mc .rdi) q)
    (hWk : ∀ m i, 0 < i → i < T → WordAt ((r.s m).view (arch lib Call Spawn) 0) (onceAddr wp i) 4 0 →
      ∀ q, InRange (parkerOf ((r.s m).view (arch lib Call Spawn) 0) wp i) 4 q → ¬ WordByte (reg mc .rdi) q)
    (hWl : ∀ m t, (r.s m).thr 0 = some t → ∀ q,
      libWr rt (fun _ ↦ InRange (t.tb + off) 4) (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data q →
        ¬ WordByte (reg mc .rdi) q)
    (hE : ∀ q, WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) e₀ q → ¬ WordByte (reg mc .rdi) q) {Tp : Nat} :
    ∀ M, (∀ m, m < M → Q 0 m → ¬ IS r 0 m →
        Rq 0 m ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j' m')) → Q 0 m → IS r 0 m →
        Keep0At r (reg mc .rdi) Tp m := by
  intro M hR m hmM hF hq hIS
  rcases site0_pos hsys hsp hl hFx hsps hQo hQw hoff hD0 hth0 h0u hBc has hsn hne hs hQ0 hRq hnd hown hstk herr hnE
      hx hxm hret hend hslot hcnt hopen hIl hnout M hR m hmM hF hq with ⟨h1, h2, hpos⟩ | ⟨h1, h2, hpos, hpc⟩
  · by_cases hlt : ∃ t, (r.s m).thr 0 = some t ∧ lib t.st.pc
    · have hf := (open_wake hsys hQo hFx hoff hsps hown hstk hpos hlt (hnd m h1 h2) (herr m h1 h2)
        (fun hn ↦ absurd hIS hn) (Ro := fun _ ↦ True)
        (Wo := fun q ↦ ∃ t, (r.s m).thr 0 = some t ∧
          libWr rt (fun _ ↦ InRange (t.tb + off) 4) (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data q)
        (fun hn ↦ absurd hIS hn) (fun t ht q h ↦ ⟨t, ht, h⟩) fun _ _ _ _ ↦ trivial).1
      exact keep0_foot hIS hf (fun q ⟨t, ht, hq⟩ ↦ hWl m t ht q hq) (hlw m)
    · exact keep0_open hsys hsp hQo hpos (fun t ht ↦ ⟨hnd m h1 h2 t ht, fun hl ↦ hlt ⟨t, ht, hl⟩⟩) hIS (hlw m) hWa
        (hWk m)
  · exact keep0_wait hsys hsp hQw hpos hE hpc hIS (hlw m) (hmapE m)

include hsys hsp in
/-- **`site_feet`'s `hb0g`: in its opening thread 0's buffer names no byte of the generation** (`site0_pos`: it is in
`OpenPos`, its buffer `OpenB`, apart from the generation by `openB_gen`, `priv` and the return slot apart from it:
`hWg`). So a flush of thread 0 there leaves the generation (`site_feet`'s `hmv`). -/
theorem site0_gen (hl : DispLay th X job J R W cell S ctr) {rt : Runtime} {off : BitVec 64}
    (hFx : FutexCalls rt Call off)
    (hsps : ∀ tb g st g' st' o, Spawn tb g st g' st' o → st.pc ≠ Kraken.label! "syscall") {Ss T : Nat}
    {wp : BitVec 64} {σ : RtState}
    {slot priv : BitVec 64 → Prop} {o : MachineState} {mc : MachineData} {Jo I : MachineState → Prop}
    {μ : MachineState → Nat} {out : Int64} (hQo : QuietOpen Host.exe rt Ss T wp σ slot priv o mc Jo μ)
    (hQw : QuietWait Host.exe (reg mc .rdi) slot mc Jo out I) (hoff : SeqOffLib.Open lib rt Ss mc Jo μ)
    {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop} {a b s e₀ : Nat}
    (hD0 : D 0) (hth0 : th 0 = 0) (h0u : ∀ u, D u → th u = 0 → u = 0) (hBc : ∀ q, B 0 q → ¬ InRange ctr 8 q)
    (has : a ≤ s) (hsn : s ≤ n 0) (hne : n 0 < e₀)
    (hs : OpenPos r priv mc Jo s)
    (hQ0 : ∀ m, Q 0 m ↔ (s ≤ m ∧ m < n 0) ∨ (e₀ ≤ m ∧ m < b))
    (hRq : ∀ m d d', Rq 0 m d d' → (∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run) →
      (e₀ ≤ m → m < b → BufIn r 0 m (WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) e₀)) →
      (s ≤ m → m < n 0 → OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc)
      (OpenKeep Ss slot priv mc) d d') ∧ (e₀ ≤ m → m < b → OthersWait (reg mc .rdi) slot d d'))
    (hnd : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel)
    (hown : ∀ g q, OpenKeep Ss slot priv mc q ∨ InRange (reg mc .rdi) poolBytes q ∨
      InRange wp (workerBytes * T) q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨
      InRange (rspOf mc + 8#64) 8 q → ¬ Call.own g q)
    (hstk : ∀ g q, scratch mc rt.budget q → ¬ Call.own g q)
    (herr : ∀ m, s ≤ m → m < n 0 → ∀ t, (r.s m).thr 0 = some t → ∀ q, InRange (t.tb + off) 4 q →
      ¬ OpenKeep Ss slot priv mc q ∧ ¬ InRange wp (workerBytes * T) q)
    (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n')
    {Rl : DataMem → DataMem → Prop} {J' : DataMem → Prop}
    (hx : ∃ t, (r.s (n 0)).thr 0 = some t ∧ Lift.At Rl t ((r.s (n 0)).view (arch lib Call Spawn) 0)
      ⟨X 0, Kraken.label! drainLabel⟩)
    (hxm : rspOf (X 0) = rspOf mc ∧ reg (X 0) .rdi = reg mc .rdi) (hret : retOf (X 0) = retOf mc)
    (hend : ∃ t', (r.s e₀).thr 0 = some t' ∧ t'.mode = .run ∧
      EndsAt (X 0) J' AtStop t' ((r.s e₀).view (arch lib Call Spawn) 0) ∧ ¬ AtStop t'.st)
    (hslot : ∀ q, slot q → ((r.s e₀).view (arch lib Call Spawn) 0).get? q = mc.dmem.get? q)
    (hcnt : ∀ q, Counts (reg mc .rdi) q → (((r.s e₀).view (arch lib Call Spawn) 0).get? q).isSome)
    (hopen : ∃ k < entryClosed, WordAt ((r.s e₀).view (arch lib Call Spawn) 0)
      (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 k)
    (hIl : ∀ st, I st → ¬ lib st.pc)
    (hnout : ∀ m, e₀ ≤ m → m < b → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out)
    (hWg : ∀ q, priv q ∨ InRange (rspOf mc) 8 q → ¬ InRange (reg mc .rdi) 8 q) :
    ∀ M, (∀ m, m < M → Q 0 m → ¬ IS r 0 m →
        Rq 0 m ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j' m')) → s ≤ m → m < n 0 →
        BufIn r 0 m (fun q ↦ ¬ InRange (reg mc .rdi) 8 q) := by
  intro M hR m hmM hF h1 h2
  rcases site0_pos hsys hsp hl hFx hsps hQo hQw hoff hD0 hth0 h0u hBc has hsn hne hs hQ0 hRq hnd hown hstk herr hnE
      hx hxm hret hend hslot hcnt hopen hIl hnout M hR m hmM hF ((hQ0 m).2 (.inl ⟨h1, h2⟩)) with
    ⟨-, -, _, -, -, -, hb⟩ | ⟨h1', -⟩
  · exact hb.mono fun _ h ↦ openB_gen hWg h
  · exact absurd h1' (by omega)

end

end ProverAsm.Threads.Pool

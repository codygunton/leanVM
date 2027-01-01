import ProverX64V3Clmul.Runtime.Threads.Pool.Foot

/-!
# Thread 0's footprint at a dispatch site, out of `drain` (threads, step 2)

The footprint table at a site (`site_feet`) asks a footprint `FootAt` of every thread out of `drain` at each move of the window, thread 0
(the dispatcher) included: between its bump of the generation and its call of `drain` (the wake loop over the
workers' array, the parker `xchgl`, the futex wake), and after `drain` returns (the close of the entry word, the spin
on `exited`). Every site's sequential proof already walks that code, as the contract's `QuietOpen` (from the opening to
`drain`'s call, `Open.check`) and `QuietWait` (from `drain`'s return to the wait's end, `Quiet.check`), which
`DispatchAt.opened` and `.quiet` carry: each instruction there is a `step1In` with a stated read set and write set
on the site's own state, whatever the other threads write.

- `land_zero`, `ctr_window_start`: the window starts at the moment after the opening's `0` to the counter lands, where
  the counter is `0` and mapped (`site_feet`'s counter at `a`, from its `hz0`);
- `foot_in` (`Pool/Foot.lean`) is the tool: a thread whose own state on its view steps within `Rd` and `Wr`
  (`step1In`, no place of the library) is within its footprint;
- `foot_open`: thread 0 in a state of `QuietOpen`'s `J` on its view, neither at `drain`'s entry nor at the futex wake:
  it reads only the site's slots and `priv`, the array's address and length, the GOT, a word of a worker's entry, the
  generation and the parker words of started workers, and writes only `priv`, the return slot of `drain`'s call, the
  generation and those parker words;
- `foot_wait`: thread 0 in a state of `QuietWait`'s `I` on its view, not at its `out`: it reads only its slots and the
  pool's counts, and writes only the entry word;
- `foot_wake` (`wake_moves`, `wake_keeps`): a thread at the futex wake (a `syscall` with `FutexWakeArgs`, no `StepAt`)
  reads only the call's stack and the 8 bytes above its return address and writes only `libWr` with its `errno`
  word (`FutexCalls`), its buffer empty; the library's state stays.

What stays open for `hC` at a site: thread 0's position through the window (`J` on its view kept by the others'
moves: `QuietOpen.others` under `OthersOpen`, `QuietWait.others` under `OthersWait`, discharged from the others'
footprints); its buffer (the
opening's stores to `exited` and the entry word until the bump drains them; after `drain`, `drain`'s writes until the
close drains them).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (At IS)

/-! ## The window's start: the opening's `0` to the counter lands -/

/-- **Where the opening's `0` lands on a word, the word is `0` and mapped**: the entry names each of its 8 bytes with
`0` (`IsZ`, a store of an aligned word is one such entry). At the moment after the landing of thread 0's
`movq $0, 128(%r14)` this is the counter `0` and mapped at `site_feet`'s `a` (its `hz0`). -/
theorem land_zero {a : BitVec 64} {e : Ent} (hz : IsZ a e) (m : DataMem) :
    wordOf (Ent.apply m e) a 8 = 0 ∧ Mapped (Ent.apply m e) a 8 := by
  have hg : ∀ i < 8, (Ent.apply m e).get? (a + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    rw [apply_eq]
    exact get_foldl_on _ _ _ _ (hz.all i hi) fun x hx _ ↦ (hz.bytes x hx).2
  exact ⟨wordOf_zero hg, fun i hi ↦ by rw [hg i hi]; rfl⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`hc0` and `hm0` at the moment after the counter's `0` lands**: a move at `a` that applies an entry `IsZ` of the
counter to memory (a flush of thread 0's store of the opening) leaves the counter `0`, so at most the tasks, and
mapped at `a + 1`. -/
theorem ctr_window_start {r : Run (arch lib Call Spawn)} {ctr : BitVec 64} {a : Nat} {e : Ent} (hz : IsZ ctr e)
    (hm : (r.s (a + 1)).mem = Ent.apply (r.s a).mem e) (tasks : Nat) :
    wordOf (r.s (a + 1)).mem ctr 8 ≤ tasks ∧ Mapped (r.s (a + 1)).mem ctr 8 := by
  rw [hm]
  obtain ⟨h0, hmap⟩ := land_zero hz (r.s a).mem
  exact ⟨h0 ▸ Nat.zero_le _, hmap⟩

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

/-- **What thread 0 reads in the window from the opening to `drain`'s call** (`QuietOpen.quiet`), at its memory `d`:
its slots and `priv`, the array's address and length, the GOT, the words of the workers' entries (the handle, the
`Once` word, the parked flag), the generation, and the parker words of workers that have started. -/
def OpenRd [Kraken.Labels] (T : Nat) (wp : BitVec 64) (slot priv : BitVec 64 → Prop) (m : MachineData) (d : DataMem)
    (q : BitVec 64) : Prop :=
  slot q ∨ priv q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1 ∨
    (∃ i < T, InRange (wp + BitVec.ofNat 64 (workerBytes * i + workerThread)) 8 q ∨ InRange (onceAddr wp i) 4 q ∨
      InRange (wp + BitVec.ofNat 64 (workerBytes * i + workerParked)) 1 q) ∨
    InRange (reg m .rdi) 8 q ∨
    ∃ i, 0 < i ∧ i < T ∧ WordAt d (onceAddr wp i) 4 0 ∧ InRange (parkerOf d wp i) 4 q

/-- **What thread 0 writes in that window**, at its memory `d`: `priv`, the return slot of `drain`'s call, the
generation, and the parker words of workers that have started. -/
def OpenWr [Kraken.Labels] (T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop) (m : MachineData) (d : DataMem)
    (q : BitVec 64) : Prop :=
  priv q ∨ InRange (rspOf m) 8 q ∨ InRange (reg m .rdi) 8 q ∨
    ∃ i, 0 < i ∧ i < T ∧ WordAt d (onceAddr wp i) 4 0 ∧ InRange (parkerOf d wp i) 4 q

include hsys hsp in
/-- **Thread 0 between the opening and `drain`'s call is within its footprint**: in a state of `QuietOpen`'s `J` on
its view, at no place of the library (so neither at `drain`'s entry nor at the futex wake), it reads only `OpenRd`
and writes only `OpenWr` (within `Wo`), its buffer naming only `B` (within `Wo`). -/
theorem foot_open {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {m : Nat} {t : Thr MachineState}
    {Wo B : BitVec 64 → Prop} (ht : (r.s m).thr 0 = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hd : t.st.pc ≠ Kraken.label! drainLabel)
    (hJ : J (view t.st ((r.s m).view (arch lib Call Spawn) 0))) (hb : BufIn r 0 m B) (hBW : ∀ q, B q → Wo q)
    (hWW : ∀ q, OpenWr T wp priv mc ((r.s m).view (arch lib Call Spawn) 0) q → Wo q) :
    FootAt r 0 m Wo (OpenRd T wp slot priv mc ((r.s m).view (arch lib Call Spawn) 0)) := by
  rcases hQ.quiet _ hJ with ⟨hpc, -⟩ | ⟨a, ha, hs⟩ | ⟨a, ha, -, hs⟩ | ⟨_, -, -, -, hpc, -⟩
  · exact absurd hpc hd
  · refine (foot_in hsys hsp ht hr hl hs hb hBW fun q hq ↦ hWW q ?_).mono (fun _ h ↦ h) fun q hq ↦ ?_
    · rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
    · rcases hq with hq | hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · obtain ⟨i, hi, rfl | rfl | rfl⟩ := ha
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hq⟩))))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr (.inl hq)⟩))))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr (.inr hq)⟩))))
  · have hin : ∀ q, InRange a.1 a.2 q → OpenWr T wp priv mc ((r.s m).view (arch lib Call Spawn) 0) q ∧
        OpenRd T wp slot priv mc ((r.s m).view (arch lib Call Spawn) 0) q := fun q hq ↦ by
      rcases ha with rfl | ⟨i, h0, hi, hw, rfl⟩
      · exact ⟨.inr (.inr (.inl hq)), .inr (.inr (.inr (.inr (.inr (.inl hq)))))⟩
      · exact ⟨.inr (.inr (.inr ⟨i, h0, hi, hw, hq⟩)), .inr (.inr (.inr (.inr (.inr (.inr ⟨i, h0, hi, hw, hq⟩)))))⟩
    exact (foot_in hsys hsp ht hr hl hs hb hBW fun q hq ↦ hWW q (hin q hq).1).mono (fun _ h ↦ h) fun q hq ↦ (hin q hq).2
  · exact absurd (hpc ▸ hsys) hl

include hsys in
/-- **A futex wake's move** (`FutexCalls`, a `syscall` with `FutexWakeArgs`): the library's state stays, and memory
changes only in the call's writes and the library's bytes. -/
theorem wake_moves {rt : Runtime} {off : BitVec 64} (hF : FutexCalls rt Call off) {tb : BitVec 64} {g₀ g : G}
    {st : MachineState} {d : DataMem} {l : MachineState} {es : List Ent}
    (hpc : st.pc = Kraken.label! "syscall") (hargs : FutexWakeArgs (view st d).data)
    (hmv : Moves (arch lib Call Spawn) tb g₀ (st, d) g (l, es)) :
    g = g₀ ∧ SameOutside d (es.foldl Ent.apply d)
      (fun q ↦ Call.wr tb g₀ (view st d) q ∨ Call.own g₀ q ∨ Call.own g q) := by
  obtain ⟨h1, h2⟩ := hmv
  have hpc' : (view st d).pc = Kraken.label! "syscall" := hpc
  obtain ⟨-, -, hiff, -⟩ := (hF tb g₀ (view st d) hpc').1 hargs
  rcases h1 with ⟨hl, hk⟩ | ⟨hnl, -⟩
  · have hW := (hiff _).1 hk
    have h0 : Call.call tb g₀ (view st d) fun g' _ ↦ g' = g₀ :=
      (hiff _).2 ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.1,
        fun _ _ hr ↦ hr.2.2.2.2.2.2.1⟩
    refine h2 (fun g' x ↦ g' = g₀ ∧ SameOutside d (x.2.foldl Ent.apply d)
      (fun q ↦ Call.wr tb g₀ (view st d) q ∨ Call.own g₀ q ∨ Call.own g' q)) (.inl ⟨hl, ?_⟩)
    refine Call.mono _ _ _ _ _ (fun g' st' h es hes ↦ ⟨h.1, ?_⟩) (Call.frame _ _ _ _ h0)
    rw [hes.1]
    exact h.2
  · exact absurd hpc (fun h ↦ hnl (h ▸ hsys))

include hsys in
/-- **A futex wake keeps what its call does not write**: a step of thread `i` at `syscall` with `FutexWakeArgs`, its
buffer empty and no `Spawn` there, leaves its buffer empty and keeps on its view every byte off `Wr` (which holds the
call's writes) and off the library's bytes after it. -/
theorem wake_keeps {rt : Runtime} {off : BitVec 64} (hF : FutexCalls rt Call off) {S S' : Sys MachineState DataMem Ent G}
    {i : Nat} {t : Thr MachineState} {Wr : BitVec 64 → Prop} (h : Step (arch lib Call Spawn) i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hpc : t.st.pc = Kraken.label! "syscall")
    (hargs : FutexWakeArgs (view t.st S.mem).data) (hb : S.buf i = [])
    (hsp0 : ∀ g l o, ¬ Spawn t.tb S.lib (view t.st S.mem) g l o)
    (hW : ∀ q, Call.wr t.tb S.lib (view t.st S.mem) q → Wr q) :
    S'.buf i = [] ∧ Lift.Keeps (fun q ↦ ¬ Wr q ∧ ¬ Call.own S'.lib q) (S.view (arch lib Call Spawn) i)
      (S'.view (arch lib Call Spawn) i) := by
  have hv : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, hb, Arch.view]
  cases h with
  | exec ht' _ _ _ _ hnd _ _ =>
    rw [ht] at ht'; cases ht'
    exact absurd (.inr ⟨hpc, BitVec.eq_of_toNat_eq hargs.1⟩) hnd
  | execD ht' _ _ _ _ _ hm hvw =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hg, hso⟩ := wake_moves hsys hF hpc hargs hm
    refine ⟨by simp [Sys.set], fun q hq ↦ ?_⟩
    simp only [Sys.view, Sys.set, ↓reduceIte, List.flatten_nil, hb]
    rw [← hvw]
    refine hso q fun hq' ↦ ?_
    rcases hq' with h | h | h
    · exact hq.1 (hW q h)
    · subst hg; exact hq.2 h
    · exact hq.2 h
  | sleep ht' _ _ hw _ =>
    rw [ht] at ht'; cases ht'
    have h129 := hargs.2.1
    simp only [arch] at hw
    split at hw
    · rename_i hc
      obtain ⟨-, -, h128 | h137, -⟩ := hc
      · have : (reg t.st.data .rdx).toNat = 128 := by rw [h128]; rfl
        exact absurd (this.symm.trans h129) (by decide)
      · have : (reg t.st.data .rdx).toNat = 137 := by rw [h137]; rfl
        exact absurd (this.symm.trans h129) (by decide)
    · exact absurd hw (by simp)
  | wake _ _ ht' _ _ _ hm hvw _ _ =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hg, hso⟩ := wake_moves hsys hF hpc hargs hm
    refine ⟨hb, fun q hq ↦ ?_⟩
    simp only [Sys.view, hb, List.flatten_nil, Arch.view, List.foldl_nil]
    rw [← hvw]
    refine hso q fun hq' ↦ ?_
    rcases hq' with h | h | h
    · exact hq.1 (hW q h)
    · subst hg; exact hq.2 h
    · exact hq.2 h
  | spurious ht' hm =>
    rw [ht] at ht'; cases ht'
    rw [hr] at hm; cases hm
  | resume ht' hm =>
    rw [ht] at ht'; cases ht'
    rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs =>
    rw [ht] at ht'; cases ht'
    exact absurd hs.1 (hsp0 _ _ _)

include hsys in
/-- **Thread `i` at a futex wake is within its footprint** (`FutexCalls`): it reads only the call's stack and the 8
bytes above its return address (`libRd rt futexRd`), writes only `Wo` (which holds `libWr` with its `errno` word),
and its buffer is empty; no `Spawn` at `syscall`. -/
theorem foot_wake {rt : Runtime} {off : BitVec 64} (hF : FutexCalls rt Call off) {i m : Nat} {t : Thr MachineState}
    {Wo : BitVec 64 → Prop} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Kraken.label! "syscall")
    (hargs : FutexWakeArgs (view t.st ((r.s m).view (arch lib Call Spawn) i)).data) (hb : (r.s m).buf i = [])
    (hsp0 : ∀ g l o, ¬ Spawn t.tb (r.s m).lib (view t.st (r.s m).mem) g l o)
    (hWo : ∀ q, libWr rt (fun _ ↦ InRange (t.tb + off) 4) (view t.st ((r.s m).view (arch lib Call Spawn) i)).data q →
      Wo q) :
    FootAt r i m Wo (libRd rt futexRd (view t.st ((r.s m).view (arch lib Call Spawn) i)).data) := by
  have hv : (r.s m).view (arch lib Call Spawn) i = (r.s m).mem := by simp [Sys.view, hb, Arch.view]
  have hpc' : (view t.st ((r.s m).view (arch lib Call Spawn) i)).pc = Kraken.label! "syscall" := hpc
  obtain ⟨hrd, hwr, -⟩ := (hF t.tb (r.s m).lib _ hpc').1 hargs
  refine ⟨fun hIS ↦ ?_, fun _ t' ht' q hq ↦ ?_, fun e he ↦ by rw [hb] at he; cases he⟩
  · rw [hv] at hargs hwr hWo
    obtain ⟨hb', hk⟩ := wake_keeps hsys hF hIS.2 ht hr hpc hargs hb hsp0 (Wr := Wo) fun q hq ↦ hWo q (by
      rw [hwr] at hq; exact hq)
    refine ⟨fun q hq ↦ hk q hq, fun e he ↦ ?_⟩
    rw [hb'] at he; cases he
  · obtain rfl := Option.some.inj (ht.symm.trans ht')
    rcases hq with ⟨-, hq⟩ | ⟨hnl, -⟩
    · rw [hrd] at hq; exact hq
    · exact absurd (hpc ▸ hsys) hnl

include hsys hsp in
/-- **Thread 0 in its wait after `drain` is within its footprint**: in a state of `QuietWait`'s `I` on its view, not
at its `out` and at no place of the library, it reads only its slots and the pool's counts and writes only the entry
word (within `Wo`), its buffer naming only `B` (within `Wo`). -/
theorem foot_wait {p : BitVec 64} {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop}
    {out : Int64} {I : MachineState → Prop} (hQ : QuietWait Host.exe p slot mc J out I) {m : Nat}
    {t : Thr MachineState} {Wo B : BitVec 64 → Prop} (ht : (r.s m).thr 0 = some t) (hr : t.mode = .run)
    (hl : ¬ lib t.st.pc) (hout : t.st.pc ≠ out) (hI : I (view t.st ((r.s m).view (arch lib Call Spawn) 0)))
    (hb : BufIn r 0 m B) (hBW : ∀ q, B q → Wo q)
    (hWW : ∀ q, InRange (p + BitVec.ofNat 64 poolEntry) 8 q → Wo q) :
    FootAt r 0 m Wo (fun q ↦ slot q ∨ Counts p q) := by
  rcases hQ.quiet _ hI with ⟨hpc, -⟩ | hs | ⟨-, hs⟩
  · exact absurd hpc hout
  · exact (foot_in hsys hsp ht hr hl hs hb hBW fun _ h ↦ h.elim).mono (fun _ h ↦ h) fun _ h ↦ .inl h
  · exact (foot_in hsys hsp ht hr hl hs hb hBW hWW).mono (fun _ h ↦ h) fun _ h ↦ .inr h

end

end ProverAsm.Threads.Pool

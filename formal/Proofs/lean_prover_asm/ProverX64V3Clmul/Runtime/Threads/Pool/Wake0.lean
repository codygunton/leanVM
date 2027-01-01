import ProverX64V3Clmul.Runtime.Threads.Pool.Pos0
import ProverAsm.Runtime.PoolCarry

/-!
# Thread 0 at the futex wake of a dispatch's opening (threads, step 2)

Between the opening's store to the entry word and `drain`'s call, thread 0 wakes the workers that sleep: a `syscall`
with `FUTEX_WAKE_PRIVATE` (`QuietOpen.quiet`'s fourth case). The sequential proofs give `J` after a return whose
memory differs from the call's only on its scratch stack (`NoEffectPost`); the thread model's wake (`FutexCalls`)
may also change the thread's `errno` word and the library's bytes. So the state after the real call is reached in
two parts: the call's writes on the scratch stack (`putOn`: `J` by the sequential post), then the rest, which no
byte of `OpenKeep`, of the pool, of the workers' array or of their records holds (`J` by `QuietOpen.others`).

- `SeqOffLib.Open`: the internal premise that at a place of the library a state of `J` is at `drain`'s call or at
  the wake (`QuietOpen.quiet`'s instruction cases off the library's places, until the rebuild);
- `wake_succ`: a step at `syscall` with `FutexWakeArgs` is the call's, by `FutexCalls`: the buffer was empty and is,
  the thread's new state is a return of `FutexWakeIn`, and memory is its memory;
- `putOn`, `putOn_on`, `putOn_off`: memory with the entries' bytes on `P` landed, the others not;
- `open_wake`: thread 0 in `OpenPos` at a place of the library, not at `drain`'s entry, is within the wake's
  footprint and in `OpenPos` after the move (`site0_q`'s futex wake).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (At IS)

open Classical in
/-- `d` with the bytes of the entries `es` at the addresses of `P` landed, the others not. -/
noncomputable def putOn (P : BitVec 64 → Prop) (d : DataMem) (es : List Ent) : DataMem :=
  ((es.flatMap Ent.bytes).filter fun x ↦ decide (P x.1)).foldl put d

open Classical in
/-- On `P`, `putOn` is memory with all the entries landed, when they name distinct bytes. -/
theorem putOn_on {P : BitVec 64 → Prop} {d : DataMem} {es : List Ent}
    (hn : (es.flatMap fun e ↦ e.bytes.map Prod.fst).Nodup) {q : BitVec 64} (hq : P q) :
    (putOn P d es).get? q = (es.foldl Ent.apply d).get? q := by
  have hn' : ((es.flatMap Ent.bytes).map Prod.fst).Nodup := by rwa [List.map_flatMap]
  have hv := Lift.vals_of_nodup _ d hn'
  rw [foldl_apply]
  unfold putOn
  rw [get_foldl_put (m' := (es.flatMap Ent.bytes).foldl put d) q _ d fun x hx ↦ hv x (List.mem_filter.1 hx).1]
  split
  · rfl
  · rename_i h
    refine (Lift.get_foldl_put_nmem q _ d fun hm ↦ h ?_).symm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true hq⟩, rfl⟩

open Classical in
/-- Off `P`, `putOn` is `d`. -/
theorem putOn_off {P : BitVec 64 → Prop} {d : DataMem} {es : List Ent} {q : BitVec 64} (hq : ¬ P q) :
    (putOn P d es).get? q = d.get? q := by
  unfold putOn
  refine Lift.get_foldl_put_nmem q _ d fun hm ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  exact hq (of_decide_eq_true (List.mem_filter.1 hx).2)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}
  (hsys : lib (Kraken.label! "syscall"))

/-- **The internal premise `SeqOffLib`, for a site's opening**, needed as long as `QuietOpen.quiet`'s instruction
cases do not say `¬ lib st.pc`: at a place of the C library a state of the
opening's `J` is at `drain`'s call or at the futex wake, not at a step of the library's own code. With `QuietOpen` it
is `quiet` with `¬ lib st.pc`. -/
def SeqOffLib.Open [Kraken.Labels] (lib : Int64 → Prop) (rt : Runtime) (S : Nat) (m : MachineData)
    (J : MachineState → Prop) (μ : MachineState → Nat) : Prop :=
  ∀ st, J st → lib st.pc →
    (st.pc = Kraken.label! drainLabel ∧ rspOf st.data = rspOf m ∧ reg st.data .rdi = reg m .rdi) ∨
    ∃ S', rt.budget ≤ S' ∧ S' ≤ S + drainFrame ∧ rspOf st.data = rspOf m ∧ st.pc = Kraken.label! "syscall" ∧
      FutexWakePre S' st.data ∧ CallRule st.data ∧
      ∀ st', RetOf (fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false) st.data st' → J st' ∧ μ st' < μ st

/-- The bytes that no other thread writes while thread 0 opens a dispatch (`QuietOpen.others`). -/
def OpenKeep [Kraken.Labels] (S : Nat) (slot priv : BitVec 64 → Prop) (mc : MachineData) (q : BitVec 64) : Prop :=
  slot q ∨ priv q ∨ scratchRet mc (S + drainFrame) q ∨ InRange (reg mc .rdi) 8 q ∨
    InRange (reg mc .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1

/-- **Thread 0's rely at the move `m` while it opens a dispatch**: what the others do to its view is `OthersOpen`. -/
def ORely [Kraken.Labels] (r : Run (arch lib Call Spawn)) (S T : Nat) (wp : BitVec 64) (σ : RtState)
    (slot priv : BitVec 64 → Prop) (mc : MachineData) (m : Nat) : Prop :=
  OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc) (OpenKeep S slot priv mc)
    ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)

include hsys in
/-- **A step at a futex wake is the call's** (`FutexCalls`): thread `i` at `syscall` with `FutexWakeArgs`, no
`Spawn` there, had an empty buffer and has one after; its new state `l` is a return of `FutexWakeIn` from its state
on memory, whose memory is the new memory, reached by the call's entries `es` (distinct bytes). -/
theorem wake_succ {rt : Runtime} {off : BitVec 64} (hF : FutexCalls rt Call off)
    {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} (h : Step (arch lib Call Spawn) i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hpc : t.st.pc = Kraken.label! "syscall")
    (hargs : FutexWakeArgs (view t.st (S.view (arch lib Call Spawn) i)).data)
    (hsp0 : ∀ g l o, ¬ Spawn t.tb S.lib (view t.st S.mem) g l o) :
    S.buf i = [] ∧ ∃ l g' es, S'.thr i = some { t with st := l } ∧ S'.buf i = [] ∧ S'.mem = l.data.dmem ∧
      LibEntries S.mem l.data.dmem (fun q ↦ Call.wr t.tb S.lib (view t.st S.mem) q ∨ Call.own S.lib q ∨
        Call.own g' q) (Call.fenced t.tb S.lib (view t.st S.mem)) es ∧
      RetOf (fun m m' ↦ SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (t.tb + off) 4) m q ∨
        Call.own S.lib q ∨ Call.own g' q) ∧ SavedOff (fun q ↦ Call.own S.lib q ∨ Call.own g' q ∨ False) m m' ∧
        m'.df = false) (view t.st S.mem).data l := by
  -- the call's return and entries, from a move at `syscall` on memory with an empty buffer
  have core : S.buf i = [] → ∀ {g l es}, Moves (arch lib Call Spawn) t.tb S.lib (t.st, S.mem) g (l, es) →
      LibEntries S.mem l.data.dmem (fun q ↦ Call.wr t.tb S.lib (view t.st S.mem) q ∨ Call.own S.lib q ∨
        Call.own g q) (Call.fenced t.tb S.lib (view t.st S.mem)) es ∧
      RetOf (fun m m' ↦ SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (t.tb + off) 4) m q ∨
        Call.own S.lib q ∨ Call.own g q) ∧ SavedOff (fun q ↦ Call.own S.lib q ∨ Call.own g q ∨ False) m m' ∧
        m'.df = false) (view t.st S.mem).data l := by
    intro hb g l es hm
    have hv : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, hb, Arch.view]
    rw [hv] at hargs
    obtain ⟨h1, h2⟩ := hm
    have hpc' : (view t.st S.mem).pc = Kraken.label! "syscall" := hpc
    obtain ⟨-, -, hiff, -⟩ := (hF t.tb S.lib (view t.st S.mem) hpc').1 hargs
    rcases h1 with ⟨hl, hk⟩ | ⟨hnl, -⟩
    · have hW := (hiff _).1 hk
      exact h2 (fun g' x ↦ LibEntries S.mem x.1.data.dmem (fun q ↦ Call.wr t.tb S.lib (view t.st S.mem) q ∨
          Call.own S.lib q ∨ Call.own g' q) (Call.fenced t.tb S.lib (view t.st S.mem)) x.2 ∧
        RetOf (fun m m' ↦ SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (t.tb + off) 4) m q ∨
          Call.own S.lib q ∨ Call.own g' q) ∧ SavedOff (fun q ↦ Call.own S.lib q ∨ Call.own g' q ∨ False) m m' ∧
          m'.df = false) (view t.st S.mem).data x.1)
        (.inl ⟨hl, (hiff _).2 ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1,
          hW.2.2.2.2.2.2.1, fun g' st' hr es hes ↦
            ⟨hes, hr.1, hr.2.1, hr.2.2.1, ⟨hr.2.2.2.1.1, fun q hq ↦ hr.2.2.2.1.2 q fun h ↦ hq (.inr h)⟩,
              hr.2.2.2.2.2.1⟩⟩⟩)
    · exact absurd (hpc ▸ hsys) hnl
  cases h with
  | exec ht' _ _ _ _ hnd _ _ =>
    rw [ht] at ht'; cases ht'
    exact absurd (.inr ⟨hpc, BitVec.eq_of_toNat_eq hargs.1⟩) hnd
  | execD ht' _ _ _ hb _ hm hvw =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hes, hret⟩ := core hb hm
    refine ⟨hb, _, _, _, by simp [Sys.set], by simp [Sys.set], ?_, hes, hret⟩
    simp only [Sys.set]
    rw [← hvw, ← hes.1]
    rfl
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
  | wake _ _ ht' _ hb _ hm hvw _ _ =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hes, hret⟩ := core hb hm
    refine ⟨hb, _, _, _, by simp, hb, ?_, hes, hret⟩
    show _ = _
    rw [← hvw, ← hes.1]
    rfl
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
/-- **Thread 0 at the futex wake of the opening**: in `OpenPos` at `m`, at a place of the library and not at
`drain`'s entry, it stands at the wake (`QuietOpen.quiet`'s fourth case, the others making `μ` smaller where no
instruction is). Its move is within the wake's footprint (`foot_wake`: it reads `libRd rt futexRd`, writes `libWr`
with its `errno` word, within `Ro` and `Wo`), and after it thread 0 is in `OpenPos`: by the sequential post of
the call's writes on its scratch stack (`putOn`), then by `QuietOpen.others`, the rest (its `errno` word and the
library's bytes) being none of `OpenKeep` nor of the pool's, the array's or the records' bytes (`hown`, `herr`);
its scratch stack is none of the library's (`hstk`). A move of another thread is its rely (`hR`). -/
theorem open_wake {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {off : BitVec 64} (hF : FutexCalls rt Call off)
    (hoff : SeqOffLib.Open lib rt S mc J μ)
    (hsps : ∀ tb g st g' st' o, Spawn tb g st g' st' o → st.pc ≠ Kraken.label! "syscall")
    (hown : ∀ g q, OpenKeep S slot priv mc q ∨ InRange (reg mc .rdi) poolBytes q ∨
      InRange wp (workerBytes * T) q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨
      InRange (rspOf mc + 8#64) 8 q → ¬ Call.own g q)
    (hstk : ∀ g q, scratch mc rt.budget q → ¬ Call.own g q)
    {a m : Nat} (h : OpenPos r T wp priv mc J a m) (hlt : ∃ t, (r.s m).thr 0 = some t ∧ lib t.st.pc)
    (hdr : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel)
    (herr : ∀ t, (r.s m).thr 0 = some t → ∀ q, InRange (t.tb + off) 4 q →
      ¬ OpenKeep S slot priv mc q ∧ ¬ InRange wp (workerBytes * T) q)
    (hR : ¬ IS r 0 m → ORely r S T wp σ slot priv mc m)
    {Wo Ro : BitVec 64 → Prop} (hBW : ∀ q, OpenW r T wp priv mc a m q → Wo q)
    (hWo : ∀ t, (r.s m).thr 0 = some t → ∀ q,
      libWr rt (fun _ ↦ InRange (t.tb + off) 4) (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data q → Wo q)
    (hRo : ∀ t, (r.s m).thr 0 = some t → ∀ q,
      libRd rt futexRd (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data q → Ro q) :
    FootAt r 0 m Wo Ro ∧ OpenPos r T wp priv mc J a (m + 1) := by
  obtain ⟨t, ht, hr, hJ, hb⟩ := h
  have hlt' : lib t.st.pc := by
    obtain ⟨t', ht', hl⟩ := hlt
    rwa [Option.some.inj (ht.symm.trans ht')]
  by_cases hIS : IS r 0 m
  swap
  · -- another thread's move: thread 0 stays, its view kept as `OthersOpen` says
    have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
    exact ⟨⟨fun h ↦ absurd h hIS, fun h ↦ absurd h hIS, hb.mono hBW⟩, t, ht', hr,
      (hQ.others _ _ hJ (hR hIS)).1,
      bufIn_next (hb.mono fun _ h ↦ h.mono (Nat.le_succ m)) fun h ↦ absurd h hIS⟩
  -- thread 0 stands at the futex wake
  rcases hoff _ hJ hlt' with ⟨hpc', -⟩ | ⟨S', hbS, -, hsp, hsy, hpre, -, hret⟩
  · exact absurd hpc' (hdr t ht)
  have hargs : FutexWakeArgs (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data :=
    ⟨hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2⟩
  have hsp0 : ∀ g l o, ¬ Spawn t.tb (r.s m).lib (view t.st (r.s m).mem) g l o := fun g l o hs' ↦
    hsps _ _ _ _ _ _ hs' hsy
  obtain ⟨hb0, l, g', es, htl, hbl, hml, hes, hret'⟩ := wake_succ hsys hF hIS.2 ht hr hsy hargs hsp0
  refine ⟨(foot_wake hsys hF ht hr hsy hargs hb0 hsp0 (hWo t ht)).mono (fun _ h ↦ h) (hRo t ht), _, htl, hr,
    ?_, fun e he ↦ by rw [hbl] at he; cases he⟩
  have hv0 : (r.s m).view (arch lib Call Spawn) 0 = (r.s m).mem := by simp [Sys.view, hb0, Arch.view]
  have hv1 : (r.s (m + 1)).view (arch lib Call Spawn) 0 = l.data.dmem := by
    simp [Sys.view, hbl, Arch.view, hml]
  rw [hv1]
  rw [hv0] at hret hsp hpre
  -- the call's writes on its scratch stack first
  generalize hP : scratch (view t.st (r.s m).mem).data rt.budget = P
  have hsc : ∀ q, P q → scratch mc rt.budget q := fun q h ↦ by
    rw [← hP] at h
    unfold scratch at h ⊢
    rwa [← hsp]
  have hon : ∀ q, P q → (putOn P (r.s m).mem es).get? q = l.data.dmem.get? q := fun q hq ↦ by
    rw [putOn_on hes.2.1 hq, hes.1]
  have hoff : ∀ q, ¬ P q → ¬ InRange (t.tb + off) 4 q → (∀ g, ¬ Call.own g q) →
      l.data.dmem.get? q = (putOn P (r.s m).mem es).get? q := fun q hq he ho ↦ by
    rw [putOn_off hq]
    exact hret'.2.2.1 q fun h ↦ h.elim (fun h ↦ h.elim (hP ▸ hq) he) fun h ↦ h.elim (ho _) (ho _)
  have hag : ∀ q, ¬ InRange (t.tb + off) 4 q → (∀ g, ¬ Call.own g q) →
      l.data.dmem.get? q = (putOn P (r.s m).mem es).get? q := fun q he ho ↦ by
    by_cases hq : P q
    · exact (hon q hq).symm
    · exact hoff q hq he ho
  have hJ1 := (hret ⟨{ l.data with dmem := putOn P (r.s m).mem es }, l.pc⟩ ⟨hret'.1, hret'.2.1,
    ⟨fun q hq ↦ putOn_off fun h ↦ hq (scratch_mono' hpre.1 hbS (hP ▸ h)), hret'.2.2.2.1.1, fun q hq ↦ by
      by_cases hPq : P q
      · rw [hon q hPq]
        exact hret'.2.2.2.1.2 q (fun h ↦ h.elim (hstk _ q (hsc q hPq)) fun h ↦ h.elim (hstk _ q (hsc q hPq)) id) hq
      · rw [putOn_off hPq]; exact hq⟩, hret'.2.2.2.2⟩).1
  -- then the rest, which the others' rely allows
  refine (hQ.others _ l.data.dmem hJ1 ⟨fun q hk ↦ hag q (fun he ↦ (herr t ht q he).1 hk)
    fun g ↦ hown g q (.inl hk), fun q hq hm ↦ ?_, Woken.of_kept fun q hq ↦ hag q (fun he ↦ (herr t ht q he).2 hq)
    fun g ↦ hown g q (.inr (.inr (.inl hq)))⟩).1
  by_cases hPq : P q
  · rwa [hon q hPq] at hm
  · rw [putOn_off hPq] at hm
    exact hret'.2.2.2.1.2 q (fun h ↦ h.elim (hown _ q (.inr hq)) fun h ↦ h.elim (hown _ q (.inr hq)) id) hm

end

end ProverAsm.Threads.Pool

import ProverX64V3Clmul.Runtime.Threads.Start.Stage9
import ProverX64V3Clmul.Runtime.Threads.Start.LzAccess

/-!
# `lazy_init`'s calls of `pthread_key_create` and `pthread_key_delete` (threads, a thread's start)

`LazyKey::lazy_init` makes its keys by `pthread_key_create` (8, 17) and deletes one it made by `pthread_key_delete`
(22, 33). Each call is `lcall_upto_w`'s library step (`hstep`: `lib_at` with `start_cut` and `start_atom`, the
contract's disjunct `startIn_keyCreate`, `startIn_keyDelete`), and its contract's guarantee on the run's library
states (`libCall_at`, for `lcall_upto_w`'s `Q`):

- `create_step`, `create_post`: the out word (in `lazy_init`'s frame, RDI at the site) mapped, not wrapping, off
  the call's stack and off the runtime's GOT slots (`StackGotApart`); after the call every live key is live, and on
  success the out word holds a key live after it and not before;
- `delete_step`, `delete_post`: the key (EDI at the site) live where the call starts (`Lw`); after it every live key
  but it is live.

`factsOff_lz`: the stage's facts are off the `errno` word and `DTORS` (which `lazy_init`'s `lock cmpxchgq` writes),
by `StartWordsApart`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {rt : Runtime}
  {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Lg : G → Prop}

/-- `pthread_key_create`'s entry is none of `__cxa_thread_atexit_impl`'s, `pthread_setspecific`'s,
`pthread_setname_np`'s (`StartApart`). -/
theorem StartLibs.create_ne (h : StartLibs lib Call Spawn rt off B K Lg) :
    Kraken.label! "pthread_key_create" ≠ Kraken.label! "__cxa_thread_atexit_impl" ∧
      Kraken.label! "pthread_key_create" ≠ Kraken.label! "pthread_setspecific" ∧
      Kraken.label! "pthread_key_create" ≠ Kraken.label! "pthread_setname_np" := by
  have hnd := h.startApart.1
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;> simp [startHeapAddrs, e] at hnd

/-- `pthread_key_delete`'s entry is none of the other start entries it could be taken for, nor `free`'s
(`StartApart`). -/
theorem StartLibs.delete_ne (h : StartLibs lib Call Spawn rt off B K Lg) :
    Kraken.label! "pthread_key_delete" ≠ Kraken.label! "pthread_key_create" ∧
      Kraken.label! "pthread_key_delete" ≠ Kraken.label! "__cxa_thread_atexit_impl" ∧
      Kraken.label! "pthread_key_delete" ≠ Kraken.label! "pthread_setspecific" ∧
      Kraken.label! "pthread_key_delete" ≠ Kraken.label! "pthread_setname_np" ∧
      Kraken.label! "pthread_key_delete" ≠ Kraken.label! glibcAlloc.free := by
  have hnd := h.startApart.1
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;> simp [startHeapAddrs, e] at hnd

/-- `pthread_key_create`'s entry is not `free`'s (`StartApart`). -/
theorem StartLibs.create_ne_free (h : StartLibs lib Call Spawn rt off B K Lg) :
    Kraken.label! "pthread_key_create" ≠ Kraken.label! glibcAlloc.free := fun e ↦ by
  have hnd := h.startApart.1
  simp [startHeapAddrs, e] at hnd

end

section
variable [Host] {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- **The stage's facts are off the `errno` word and `DTORS`** (`StartWordsApart`: `DTORS` is one of
`startBlocks`, apart from the others and from the bytes the start reads). -/
theorem factsOff_lz (hw : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num) :
    FactsOff L i box tp dp p wp np nl num
      (fun q ↦ InRange ((L.tls i).1 + L.errnoOff) 4 q ∨ InRange (addrOf dtorsKeyLabel) 8 q) := by
  have he := factsOff_errno hw
  have hd : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → ¬ InRange box 24 q ∧ ¬ InRange dp 56 q ∧
      ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧ ¬ InRange np (nameCopy nl) q ∧ ¬ StartImage q :=
    fun q hq ↦ hw.reads [(addrOf dtorsKeyLabel, 8)]
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ List.mem_cons_self q hq
  have hrec := (List.pairwise_cons.1 (List.pairwise_cons.1 hw.blocks).2).1 _ List.mem_cons_self
  refine ⟨fun q hq hx ↦ hx.elim (he.dp q hq) fun h ↦ (hd q h).2.1 hq,
    fun q hq hx ↦ hx.elim (he.workers q hq) fun h ↦ (hd q h).2.2.1 hq,
    fun q hq hx ↦ hx.elim (he.handle q hq) fun h ↦ hrec _ List.mem_cons_self _ List.mem_cons_self q hq h,
    fun q hq hx ↦ hx.elim (he.once q hq) fun h ↦
      hrec _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self q hq h,
    fun q hq hx ↦ hx.elim (he.words q hq) fun h ↦ (dtors_apart hw).2.2 q h (in_sub (o := 16) hq (by decide)
      (by decide)),
    fun q hq hx ↦ hx.elim (he.name q hq) fun h ↦ (hd q h).2.2.2.1 hq,
    fun q hq hx ↦ hx.elim (he.image q hq) fun h ↦ (hd q h).2.2.2.2 hq⟩

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop} {rt : Runtime}
  {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
  {L : PoolLayout} {i : Nat} {sp box tp dp p wp np : BitVec 64} {nl num : Nat} {Kx : G → Prop}
  (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
  (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
  (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q)
  (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
  {k j : Nat} {b : BitVec 64} {nF oF : Nat} {s1 s2 : MachineState}

/-- `lib_at`'s return guarantee from the site `u`, the library's states `Lg'`, the contract's `Post`: the
callee-saved registers and the direction flag, the thread's stack still mapped, and `Post` from some state. -/
abbrev LibRetQ (L : PoolLayout) (i : Nat) (u : MachineData) (Lg' : G → Prop)
    (Post : G → G → MachineData → MachineData → Prop) (m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → reg m' r = reg u r) ∧ m'.df = false ∧
    (∀ q, StkOf L i q → (u.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
    ∃ g g' m, Lg' g ∧ (∀ r, r ≠ .rsp → reg m r = reg u r) ∧ Post g g' m m'

/-- `pthread_key_create`'s guarantee (`startIn_keyCreate`): every live block and key kept and the library's bytes
kept; on success (EAX `0`) the out word holds a key live after the call and not before. -/
abbrev createPost (Call : LibCalls G) (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (g g' : G)
    (m m' : MachineData) : Prop :=
  startKeep Call B K g g' m m' ∧ ((reg m' .rax).setWidth 32 = 0 →
    ∃ n, WordAt m'.dmem (reg m .rdi) 4 n ∧ K g' n ∧ ¬ K g n)

include hL hy hFW hstko in
/-- **`pthread_key_create` at a call site of `lazy_init`** (`lcall_upto_w`'s `hstep`, nothing asked of the library's
state but `Lg`): from the callee's entry `s2` that the call instruction at `j` reached from the site `s1`, its out
word (RDI, 4 bytes in the thread's stack, mapped at the entry, not wrapping, off the call's stack and off the
runtime's GOT slots) its one named write, a step within `R` returning to `LibBack`, reading atomically. -/
theorem create_step (hce : CallEnd k j b nF oF (Kraken.label! "pthread_key_create") s1 s2)
    (hstk : ∀ q, InRange (reg s1.data .rdi) 4 q → StkOf L i q)
    (hmap : Mapped s2.data.dmem (reg s1.data .rdi) 4) (hnw : NoWrap (reg s1.data .rdi) 4)
    (hgot : GotApart (reg s1.data .rdi) 4) (hncs : ∀ q, InRange (reg s1.data .rdi) 4 q → ¬ callStk s1.data rt.budget q)
    (hsite : SiteOk L i rt b nF oF s1) :
    Lift.StepAt lib Call Spawn (L.tls i).1 (callF F L i rt s1.data (InRange (reg s1.data .rdi) 4)) R
        (fun g ↦ (Lg g ∧ Kx g) ∧ True) s2
        (LibBack k j rt.budget s1.data (StkOf L i) (InRange (reg s1.data .rdi) 4)
          (LibRetQ L i s1.data (fun g ↦ (Lg g ∧ Kx g) ∧ True) (createPost Call B K))) ∧
      Lift.AtomAt lib Call (L.tls i).1 (callW L i box) (StartRd L i box tp dp p wp np nl num) R
        (fun g ↦ Lg g ∧ Kx g) s2 := by
  have hlm : "pthread_key_create" ∈ startLabels := by simp [startLabels]
  have hl : lib (Kraken.label! "pthread_key_create") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hl2 : lib s2.pc := hce.1 ▸ hl
  have hne := hL.create_ne
  have hrdi : ∀ d, reg (view s2 d).data .rdi = reg s1.data .rdi := fun _ ↦ hce.2.2.2.1 .rdi (by decide)
  have hyL : StartHyp Call (fun g ↦ (Lg g ∧ Kx g) ∧ True) R tp (StartKeptB L i box tp dp p wp np nl num)
      (StartWr L i box tp wp num) := hy.mono_lg fun _ h ↦ h.1.1
  have hyA : StartHyp Call (fun g ↦ Lg g ∧ Kx g) R tp (StartKeptB L i box tp dp p wp np nl num)
      (StartWr L i box tp wp num) := hy.mono_lg fun _ h ↦ h.1
  refine ⟨lib_at (Lg := fun g ↦ (Lg g ∧ Kx g) ∧ True) (Rl := fun _ ↦ noBytes)
      (Wl := fun _ m ↦ InRange (reg m .rdi) 4) (Rel := fun _ ↦ noBytes)
      (Pre := fun _ m ↦ Mapped m.dmem (reg m .rdi) 4 ∧ NoWrap (reg m .rdi) 4 ∧ GotApart (reg m .rdi) 4 ∧
        ∀ q, InRange (reg m .rdi) 4 q → ¬ scratchRet m rt.budget q)
      (Post := createPost Call B K) (Wn := InRange (reg s1.data .rdi) 4) hyL hl (hL.start_ne_sys hlm)
      (start_cut hL.start hlm (fun _ _ _ h ↦ h.elim (fun h ↦ h.2)
          fun h ↦ absurd h.1 fun h' ↦ h'.elim hne.1 hne.2.1)
        fun _ _ _ h ↦ startIn_keyCreate h)
      (fun _ _ _ _ _ hpc hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc⟩)
      (fun g hg ↦ hL.ok g hg.1.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.1.2)
      (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce
      (fun g d _ _ q hq ↦ hq.elim False.elim fun h ↦ hstko g q (hstk q (by rw [← hrdi d]; exact h)))
      (fun _ d _ _ q hq ↦ by rw [← hrdi d]; exact hq)
      (fun q hq hw ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q hw)) hF) fun h ↦ h.2.2 hw) (fun g _ q hq ↦ hstko g q (hstk q hq))
      (fun g d _ hd ↦ ?_), start_atom hL.start hlm hyA hsite hce hl2
      (fun _ _ q h ↦ absurd h.1 hne.2.2)
      (fun d _ q h ↦ h.elim (fun h ↦ .inl (hstk q (by rw [← hrdi d]; exact h.2))) fun h ↦ .inr (.inr h.2))
      fun _ h ↦ .inl h⟩
  rw [hrdi d]
  refine ⟨fun x hx ↦ ?_, hnw, hgot, fun q hq hs ↦ hncs q hq ((scratchRet_callStk hce.2.2.1).1 hs)⟩
  have hq := inRange_ofNat (a := reg s1.data .rdi) hx (by decide)
  show (d.get? _).isSome
  rw [hy.keep _ _ hd _ (.inl (hstk _ hq))]
  exact hmap x hx

include hL hy hstko in
/-- **`pthread_key_create`'s guarantee on the run's library states** (`libCall_at`, `lcall_upto_w`'s `Q`): every
live key kept, and on success the out word (RDI at the site) holds a key live after the call and not before. -/
theorem create_post (hce : CallEnd k j b nF oF (Kraken.label! "pthread_key_create") s1 s2)
    (hsite : SiteOk L i rt b nF oF s1)
    (hstk : ∀ q, InRange (reg s1.data .rdi) 4 q → StkOf L i q)
    (hmap : Mapped s2.data.dmem (reg s1.data .rdi) 4) (hnw : NoWrap (reg s1.data .rdi) 4)
    (hgot : GotApart (reg s1.data .rdi) 4)
    (hncs : ∀ q, InRange (reg s1.data .rdi) 4 q → ¬ callStk s1.data rt.budget q) :
    ∀ g d, (Lg g ∧ Kx g) → True → R s2.data.dmem d → Call.call (L.tls i).1 g (view s2 d) fun g' st' ↦
      (∀ v, K g v → K g' v) ∧ ((reg st'.data .rax).setWidth 32 = 0 →
        ∃ n, WordAt st'.data.dmem (reg s1.data .rdi) 4 n ∧ K g' n ∧ ¬ K g n) := by
  have hlm : "pthread_key_create" ∈ startLabels := by simp [startLabels]
  have hne := hL.create_ne
  have hrdi : ∀ d, reg (view s2 d).data .rdi = reg s1.data .rdi := fun _ ↦ hce.2.2.2.1 .rdi (by decide)
  intro g d hg _ hd
  have h := libCall_at (tb := (L.tls i).1) (Lg := fun g ↦ Lg g ∧ Kx g) (Rl := fun _ ↦ noBytes)
    (Wl := fun _ m ↦ InRange (reg m .rdi) 4) (Rel := fun _ ↦ noBytes)
    (Pre := fun _ m ↦ Mapped m.dmem (reg m .rdi) 4 ∧ NoWrap (reg m .rdi) 4 ∧ GotApart (reg m .rdi) 4 ∧
      ∀ q, InRange (reg m .rdi) 4 q → ¬ scratchRet m rt.budget q)
    (Post := createPost Call B K) (hy.mono_lg fun _ h ↦ h.1)
    (start_cut hL.start hlm (fun _ _ _ h ↦ h.elim (fun h ↦ h.2)
        fun h ↦ absurd h.1 fun h' ↦ h'.elim hne.1 hne.2.1)
      fun _ _ _ h ↦ startIn_keyCreate h)
    (fun g hg ↦ hL.ok g hg.1) hstko hsite hce
    (fun g d _ _ q hq ↦ hq.elim False.elim fun h ↦ hstko g q (hstk q (by rw [← hrdi d]; exact h)))
    (fun g d _ hd ↦ by
      rw [hrdi d]
      refine ⟨fun x hx ↦ ?_, hnw, hgot, fun q hq hs ↦ hncs q hq ((scratchRet_callStk hce.2.2.1).1 hs)⟩
      have hq := inRange_ofNat (a := reg s1.data .rdi) hx (by decide)
      show (d.get? _).isSome
      rw [hy.keep _ _ hd _ (.inl (hstk _ hq))]
      exact hmap x hx) KeptIn.b g d hg hd
  refine Call.mono _ _ _ _ _ (fun g' st' hp ↦ ⟨fun v hv ↦ hp.1.1.2 v hv id, fun h0 ↦ ?_⟩) h
  rw [← hrdi d]
  exact hp.2 h0

/-- `pthread_key_delete`'s guarantee (`startIn_keyDelete`): every live key but the deleted one (EDI) and every live
block kept, the library's bytes kept, EAX `0`. -/
abbrev deletePost (Call : LibCalls G) (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (g g' : G)
    (m m' : MachineData) : Prop :=
  LiveKept B K (· = keyOf m) g g' ∧ (∀ q, Call.own g q → Call.own g' q) ∧ (reg m' .rax).setWidth 32 = 0

include hL hy hFW hstko in
/-- **`pthread_key_delete` at a call site of `lazy_init`** (`lcall_upto_w`'s `hstep`, asking the key, EDI at the
site, live where the call starts): from the callee's entry `s2` that the call instruction at `j` reached from the
site `s1`, no named write, a step within `R` returning to `LibBack`, reading atomically. -/
theorem delete_step (hce : CallEnd k j b nF oF (Kraken.label! "pthread_key_delete") s1 s2)
    (hsite : SiteOk L i rt b nF oF s1) :
    Lift.StepAt lib Call Spawn (L.tls i).1 (callF F L i rt s1.data fun _ ↦ False) R
        (fun g ↦ (Lg g ∧ Kx g) ∧ K g (keyOf s1.data)) s2
        (LibBack k j rt.budget s1.data (StkOf L i) (fun _ ↦ False)
          (LibRetQ L i s1.data (fun g ↦ (Lg g ∧ Kx g) ∧ K g (keyOf s1.data)) (deletePost Call B K))) ∧
      Lift.AtomAt lib Call (L.tls i).1 (callW L i box) (StartRd L i box tp dp p wp np nl num) R
        (fun g ↦ Lg g ∧ Kx g) s2 := by
  have hlm : "pthread_key_delete" ∈ startLabels := by simp [startLabels]
  have hl : lib (Kraken.label! "pthread_key_delete") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hl2 : lib s2.pc := hce.1 ▸ hl
  have hne := hL.delete_ne
  have hyL : StartHyp Call (fun g ↦ (Lg g ∧ Kx g) ∧ K g (keyOf s1.data)) R tp
      (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num) := hy.mono_lg fun _ h ↦ h.1.1
  have hyA : StartHyp Call (fun g ↦ Lg g ∧ Kx g) R tp (StartKeptB L i box tp dp p wp np nl num)
      (StartWr L i box tp wp num) := hy.mono_lg fun _ h ↦ h.1
  exact ⟨lib_at (Lg := fun g ↦ (Lg g ∧ Kx g) ∧ K g (keyOf s1.data)) (Rl := fun _ ↦ noBytes)
      (Wl := fun _ ↦ noBytes) (Rel := fun _ ↦ noBytes) (Pre := fun g m ↦ K g (keyOf m))
      (Post := deletePost Call B K) (Wn := fun _ ↦ False) hyL hl (hL.start_ne_sys hlm)
      (start_cut hL.start hlm (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hne.1)
          fun h ↦ absurd h.1 fun h' ↦ h'.elim hne.2.1 hne.2.2.1)
        fun _ _ _ h ↦ startIn_keyDelete h)
      (fun _ _ _ _ _ hpc hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc⟩)
      (fun g hg ↦ hL.ok g hg.1.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.2.1)
      (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce
      (fun _ _ _ _ _ hq ↦ hq.elim False.elim False.elim) (fun _ _ _ _ _ h ↦ h)
      (fun _ _ h ↦ h) (fun _ _ _ h ↦ h.elim)
      (fun g d hg _ ↦ by show K g (keyOf (view s2 d).data); rw [callEnd_key hce d]; exact hg.2),
    start_atom hL.start hlm hyA hsite hce hl2 (fun _ _ q h ↦ absurd h.1 hne.2.2.2.1)
      (fun _ _ q h ↦ h.elim (fun h ↦ absurd h.1 hne.1) fun h ↦ .inr (.inr h.2)) fun _ h ↦ .inl h⟩

include hL hy hstko in
/-- **`pthread_key_delete`'s guarantee on the run's library states** (`libCall_at`, `lcall_upto_w`'s `Q`): every
live key but the deleted one (EDI at the site) kept. -/
theorem delete_post (hce : CallEnd k j b nF oF (Kraken.label! "pthread_key_delete") s1 s2)
    (hsite : SiteOk L i rt b nF oF s1) :
    ∀ g d, (Lg g ∧ Kx g) → K g (keyOf s1.data) → R s2.data.dmem d → Call.call (L.tls i).1 g (view s2 d)
      fun g' _ ↦ ∀ v, K g v → v ≠ keyOf s1.data → K g' v := by
  have hlm : "pthread_key_delete" ∈ startLabels := by simp [startLabels]
  have hne := hL.delete_ne
  intro g d hg hk hd
  have h := libCall_at (tb := (L.tls i).1) (Lg := fun g ↦ (Lg g ∧ Kx g) ∧ K g (keyOf s1.data))
    (Rl := fun _ ↦ noBytes) (Wl := fun _ ↦ noBytes) (Rel := fun _ ↦ noBytes) (Pre := fun g m ↦ K g (keyOf m))
    (Post := deletePost Call B K) (hy.mono_lg fun _ h ↦ h.1.1)
    (start_cut hL.start hlm (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hne.1)
        fun h ↦ absurd h.1 fun h' ↦ h'.elim hne.2.1 hne.2.2.1)
      fun _ _ _ h ↦ startIn_keyDelete h)
    (fun g hg ↦ hL.ok g hg.1.1) hstko hsite hce (fun _ _ _ _ _ hq ↦ hq.elim False.elim False.elim)
    (fun g d hg _ ↦ by show K g (keyOf (view s2 d).data); rw [callEnd_key hce d]; exact hg.2) KeptIn.b g d
    ⟨hg, hk⟩ hd
  refine Call.mono _ _ _ _ _ (fun g' _ hp v hv hne' ↦ hp.1.2 v hv ?_) h
  show ¬ v = keyOf (view s2 d).data
  rw [callEnd_key hce d]
  exact hne'

end

end ProverAsm.Threads.Start

import ProverX64V3Clmul.Runtime.Threads.Inv.ClaimGo

/-!
# A claim's call of the allocator, as a move of the thread model

`ClaimGo`'s segment ends take a call as one step and go on from every return its sequential contract allows
(`AllocCall`'s `back`: `CallBack` and, for an allocation, a `NewBlock` or a null answer). The thread model takes the
call as one move of the library (`arch`'s `step` at a place of `lib`: `Call.call` on the thread's view), which
`AllocCalls` makes `AllocCallIn`. Here: a move of a thread standing where the claim's walk is at the call, from a
view that agrees with the walk's state on the claim's bytes (`AllocRd`), ends where `back` applies to the thread's
own state after the move.

- `claimSteps_stepA`: a segment of `ClaimStep`s is a run of `StepA` within a rely (`calloc` as a leaf and
  `Once::call` owed);
- `callBack_of`: a return of `LibCallAt` is `CallBack`'s;
- `moves_tls`: `__tls_get_addr`, from the library's entry that the stub's jump reaches (`TlsCalls`);
- `moves_malloc`: `malloc` (`AllocCalls`), RAX null or a `NewBlock`; `go_malloc`: then `AllocCall`'s `back` applies
  at the thread's own state, `short` asked at a null answer only;
- `moves_dtor`: `__cxa_thread_atexit_impl` (`StartCalls`), EAX `0` or `LibAbort`;
- `moves_calloc`, `go_calloc`: `calloc`, RAX null or a zeroed `NewBlock`;
- `moves_memalign`, `go_memalign`: `posix_memalign`, EAX nonzero or the out word holding a `NewBlock`.

Their facts of the instance are named premises: the library owns none of the claim's bytes in any state in order
(`hnot`), nor the thread's `errno` word or the GOT (`herr`, `hgot`); the view maps no byte of the hole (`hhole`); a
block handed out ends below `2 ^ 64` (`hsz`: `Handed` gives `NoWrap`, an end at most `2 ^ 64`; no source yet).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

local notation "A" => arch lib Call Spawn

omit [Host] in
/-- Byte `i < n` past `a` is in the `n` bytes from `a`. -/
theorem inRange_of_lt {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  simp only [InRange]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

omit [Host] in
/-- The return address's 8 bytes are in a call's stack. -/
theorem scratchRet_ret {m : MachineData} {n : Nat} (h : StackOk m n) {j : Nat} (hj : j < 8) :
    scratchRet m n (rspOf m + BitVec.ofNat 64 j) := by
  have e : rspOf m + BitVec.ofNat 64 j = rspOf m - BitVec.ofNat 64 n + BitVec.ofNat 64 (n + j) := by
    have := h.1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact inRange_of_lt (by omega)

/-- **The return of a claim's call is `CallBack`'s**: a return of `LibCallAt` (the library's states before and
after in order, `g` and `g''`) from the view `d` of the walk's state `st`, the call's named writes `Wn` the bytes `X`
the claim lets it write and the caller's `errno` word, none of the claim's bytes the library's. -/
theorem callBack_of {rt : Runtime} {off tb : BitVec 64} {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData}
    {bs : List (BitVec 64 × Nat)} {st s : MachineState} {d : DataMem} {g g'' : G} {X : BitVec 64 → Prop}
    {Wn : MachineData → BitVec 64 → Prop} (hh : HeapCall rt S S' m st)
    (hok : Call.ok g) (hok'' : Call.ok g'') (hnot : ∀ g, Call.ok g → ∀ q, AllocRd S R W m bs q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ AllocRd S R W m bs q)
    (hWn : ∀ q, Wn (view st d).data q → X q ∨ InRange (tb + off) 4 q)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q)
    (hpc' : s.pc = retOf (view st d).data) (hrsp' : rspOf s.data = rspOf (view st d).data + 8#64)
    (hso : SameOutside (view st d).data.dmem s.data.dmem
      (fun q ↦ libWr rt Wn (view st d).data q ∨ Call.own g q ∨ Call.own g'' q))
    (hsv : SavedOff (fun q ↦ Call.own g'' q ∨ False) (view st d).data s.data) (hdf' : s.data.df = false) :
    CallBack S S' R W m bs X st s := by
  have hst : StackOk st.data rt.budget := ProverX64V3Clmul.Runtime.StackOk.mono hh.stack hh.budget
  have hscr := Site.stackOk_scr hh.stack hh.budget
  refine ⟨?_, hrsp', hsv.1, hdf', fun q hq hs hx ↦ ?_, fun q hq hm ↦ ?_⟩
  · rw [hpc']
    exact ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦
      hag _ (.inr (.inr (.inl (hh.sub _ (hscr.2 _ (scratchRet_ret hst hj))))))
  · -- off the call's stack and the `errno` word, a byte of the claim's is none of the library's: kept
    rw [hso q ?_]
    · exact hag q hq
    rintro ((h | h) | h | h)
    · exact hs (hscr.1 q h)
    · exact (hWn q h).elim hx fun h ↦ herr q h hq
    · exact hnot g hok q hq h
    · exact hnot g'' hok'' q hq h
  · exact hsv.2 q (fun h ↦ h.elim (hnot g'' hok'' q hq) id) (by show (d.get? q).isSome; rw [hag q hq]; exact hm)

/-- **A segment of a claim's walk is a run within a rely** (`Site.eventually_runStepIn`'s argument, for
`ClaimStep`): an instruction step by `Lift.stepA_of_acc`, a memory call by `stepAt_mem` and `atomAt_mem`; `calloc`
taken as a leaf by its own `StepA` (`hleaf`: owed, its null return the end that takes no byte,
`ClaimSafe.alloc_end0`); `Once::call` as a RUN of `StepA`
steps to its post (`honce`: owed, from `Once::call`'s walks, `OnceCallWalk`, and the closure's steps). `Once::call` is
the program's code, many instructions, so one `StepA` (one move) cannot reach its return. -/
theorem claimSteps_stepA {rt : Runtime} {tb : BitVec 64} {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop}
    {Lg : G → Prop} (hC : MemCalls rt Call) (hA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc) {Rd Wr : BitVec 64 → Prop}
    (hAg : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂) (hM : ∀ g, Lg g → ∀ q, Wr q → ¬ Call.own g q)
    (hRo : ∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hF : ∀ q, F q → ¬ Wr q)
    (hleaf : ∀ s post, LeafCallIn rt Rd Wr s post → ¬ MemCallIn rt Rd Wr s post →
      Lift.StepA lib Call Spawn tb F Wr Rd R Lg s post)
    (honce : ∀ s post, OnceCallIn Host.exe rt Rd Wr s post →
      Eventually (Lift.StepA lib Call Spawn tb F Wr Rd R Lg) post s)
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (ClaimStep lib Host.exe rt Rd Wr) Q s) :
    Eventually (Lift.StepA lib Call Spawn tb F Wr Rd R Lg) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    rcases hs with ⟨hl, hs⟩ | hs | hs
    · exact .step s mid (Lift.stepA_of_acc hAg hW (fun q _ ↦ Site.mem_allAddrs q) hF hl
        (step1Acc_iff.mpr hs)) ih
    · by_cases hm : MemCallIn rt Rd Wr s mid
      · exact .step s mid ⟨Site.stepAt_mem hC hA hlibM hsp hAg hM hRo hW (fun q _ ↦ Site.mem_allAddrs q) hF hm,
          Site.atomAt_mem hC hA hlibM hAg hm⟩ ih
      · exact .step s mid (hleaf s mid hs hm) ih
    · exact eventually_trans _ _ _ _ (honce s mid hs) ih

/-- **A claim's `__tls_get_addr` as a move**: the walk's state `st` is at the stub `__tls_get_addr@PLT`, whose jump
through the GOT slot (an instruction step) brings the thread to the library's entry with `st`'s registers. From there,
on a view `d` agreeing with `st` on the claim's bytes, the move ends at a return, `CallBack` from `st`, RAX the
thread's block plus the offset in the `tls_index`, the library's state unchanged. -/
theorem moves_tls {rt : Runtime} {off : BitVec 64} (hT : TlsCalls rt Call off) {S S' : Nat} {R W : BitVec 64 → Prop}
    {m : MachineData} {bs : List (BitVec 64 × Nat)} {tb : BitVec 64} {st : MachineState} (hh : HeapCall rt S S' m st)
    (hidx : ∀ q, InRange (reg st.data .rdi) 16 q → R q) (hnw : NoWrap (reg st.data .rdi) 16)
    (hmap : Mapped st.data.dmem (reg st.data .rdi) 16) (hlib : lib (Kraken.label! "__tls_get_addr")) {g : G}
    (hok : Call.ok g) (hnot : ∀ g, Call.ok g → ∀ q, AllocRd S R W m bs q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ AllocRd S R W m bs q)
    {l0 : MachineState} {d : DataMem} (hv : view l0 d = ⟨{ st.data with dmem := d }, Kraken.label! "__tls_get_addr"⟩)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q)
    {g' : G} {l : MachineState} {es : List Ent} (hmv : Moves A tb g (l0, d) g' (l, es)) :
    (A).view d es = l.data.dmem ∧ g' = g ∧ CallBack S S' R W m bs (fun _ ↦ False) st l ∧
      reg l.data .rax = tb + BitVec.ofNat 64 (wordOf st.data.dmem (reg st.data .rdi + 8#64) 8) := by
  have hpc0 : l0.pc = Kraken.label! "__tls_get_addr" := congrArg (·.pc) hv
  have hst : StackOk st.data rt.budget := ProverX64V3Clmul.Runtime.StackOk.mono hh.stack hh.budget
  have hsc : ∀ q, scratchRet st.data rt.budget q → AllocRd S R W m bs q := fun q hq ↦
    .inr (.inr (.inl (hh.sub q ((Site.stackOk_scr hh.stack hh.budget).2 q hq))))
  -- the `tls_index`'s offset word is in its 16 bytes
  have hin : ∀ i < 8, InRange (reg st.data .rdi) 16 (reg st.data .rdi + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have e : reg st.data .rdi + 8#64 + BitVec.ofNat 64 i = reg st.data .rdi + BitVec.ofNat 64 (8 + i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e]
    exact inRange_of_lt (by omega)
  obtain ⟨-, -, hiff⟩ := hT tb g ⟨{ st.data with dmem := d }, Kraken.label! "__tls_get_addr"⟩ rfl
  refine hmv.2 (fun g'' x ↦ (A).view d x.2 = x.1.data.dmem ∧ g'' = g ∧
      CallBack S S' R W m bs (fun _ ↦ False) st x.1 ∧
      reg x.1.data .rax = tb + BitVec.ofNat 64 (wordOf st.data.dmem (reg st.data .rdi + 8#64) 8))
    (.inl ⟨hpc0 ▸ hlib, ?_⟩)
  show Call.call tb g (view l0 d) _
  rw [hv]
  refine (hiff _).2 ⟨rfl, ⟨hok, ⟨hst.1, hst.2.1, fun i hi ↦ ?_⟩, hh.df.2, hh.df.1,
    fun q hq ↦ hnot g hok q (hsc q hq), fun i hi ↦ ?_, hnw⟩, ?_⟩
  · show (d.get? (rspOf st.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i)).isSome
    rw [hag _ (hsc _ (inRange_of_lt hi))]
    exact hst.2.2 i hi
  · show (d.get? (reg st.data .rdi + BitVec.ofNat 64 i)).isSome
    rw [hag _ (.inl (hidx _ (inRange_of_lt hi)))]
    exact hmap i hi
  rintro s ⟨hpc', hrsp', hrax, hso, hsv, -, hdf'⟩ _ es hes
  have hw : wordOf d (reg st.data .rdi + 8#64) 8 = wordOf st.data.dmem (reg st.data .rdi + 8#64) 8 :=
    wordOf_congr fun i hi ↦ hag _ (.inl (hidx _ (hin i hi)))
  exact ⟨hes.1, rfl, callBack_of (X := fun _ ↦ False) (Wn := fun _ ↦ InRange (tb + off) 4) hh hok hok hnot herr
    (fun _ h ↦ .inr h) hag hpc' hrsp'
    (fun p hp ↦ hso p fun h ↦ hp (h.elim .inl (.inr ∘ .inl))) ⟨hsv.1, fun p hp ↦ hsv.2 p fun h ↦ hp (.inl h)⟩ hdf',
    hrax.trans (by rw [← hw])⟩

/-- **A claim's `malloc` as a move**: from a view `d` agreeing with the walk's state `st` on the claim's bytes, the
library in order, the move ends at `l` with the view after it `l`'s memory, `CallBack` from `st`, and RAX null or a
`NewBlock` of the size asked, aligned as `malloc`'s. -/
theorem moves_malloc {rt : Runtime} {Al : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt Al Call off B K Img)
    (hlbl : Al.malloc = "malloc")
    (hsz : ∀ g g' m' p n, Handed Call B (fun _ ↦ False) g g' m' p n → p.toNat + n < 2 ^ 64)
    {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {tb : BitVec 64}
    {st : MachineState} (hh : HeapCall rt S S' m st) (hpc : st.pc = Kraken.label! "malloc")
    (hpos : 0 < (reg st.data .rdi).toNat) (hlib : lib st.pc) {g : G} (hok : Call.ok g)
    (hnot : ∀ g, Call.ok g → ∀ q, AllocRd S R W m bs q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ AllocRd S R W m bs q ∧ ¬ Call.own g q)
    (hgot : ∀ x ∈ runtimeSyms, ∀ i < 8, ¬ Call.own g (gotAddr x + BitVec.ofNat 64 i))
    {l0 : MachineState} {d : DataMem} (hv : view l0 d = view st d)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q) (hhole : ∀ q, InHole q → (d.get? q).isNone)
    {g' : G} {l : MachineState} {es : List Ent} (hmv : Moves A tb g (l0, d) g' (l, es)) :
    (A).view d es = l.data.dmem ∧ CallBack S S' R W m bs (fun _ ↦ False) st l ∧
      (reg l.data .rax = 0 ∨ NewBlock S R W m bs l.data.dmem (reg l.data .rax) (reg st.data .rdi).toNat ∧
        MallocAligned (reg st.data .rdi).toNat (reg l.data .rax)) := by
  have hpc0 : l0.pc = st.pc := congrArg (·.pc) hv
  have hst : StackOk st.data rt.budget := ProverX64V3Clmul.Runtime.StackOk.mono hh.stack hh.budget
  -- the call's stack is the claim's
  have hsc : ∀ q, scratchRet st.data rt.budget q → AllocRd S R W m bs q := fun q hq ↦
    .inr (.inr (.inl (hh.sub q ((Site.stackOk_scr hh.stack hh.budget).2 q hq))))
  have hheap : HeapPc Al (view st d).pc := .inl (.inl (by rw [hlbl]; exact hpc))
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g (view st d) hheap
  refine hmv.2 (fun _ x ↦ (A).view d x.2 = x.1.data.dmem ∧ CallBack S S' R W m bs (fun _ ↦ False) st x.1 ∧
      (reg x.1.data .rax = 0 ∨ NewBlock S R W m bs x.1.data.dmem (reg x.1.data .rax) (reg st.data .rdi).toNat ∧
        MallocAligned (reg st.data .rdi).toNat (reg x.1.data .rax))) (.inl ⟨hpc0 ▸ hlib, ?_⟩)
  show Call.call tb g (view l0 d) _
  rw [hv]
  -- the library's state after the call is in order too (`ok_keep`)
  refine Call.mono _ _ _ _ _
    (fun g'' s (h : (Call.ok g'' → _) ∧ (Call.ok g → Call.ok g'')) ↦ h.1 (h.2 hok)) ?_
  refine Call.ok_keep _ _ _ _ ((hiff _).2 (.inr (.inl
    ⟨by rw [hlbl]; exact hpc, hok, ⟨hst.1, hst.2.1, fun i hi ↦ ?_⟩, hh.df.2, hh.df.1, ?_, hpos, ?_⟩)))
  · show (d.get? (rspOf st.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i)).isSome
    rw [hag _ (hsc _ (inRange_of_lt hi))]
    exact hst.2.2 i hi
  · rintro q (hq | hq | hq)
    · exact hnot g hok q (hsc q hq)
    · exact hq.elim
    · exact (herr q hq).2
  rintro g'' s ⟨hpc', hrsp', hso, hsv, hhk, hdf', -, hH⟩ hok'' _ es hes
  refine ⟨hes.1, callBack_of hh hok hok'' hnot (fun q h ↦ (herr q h).1) (fun _ h ↦ .inr h) hag hpc' hrsp' hso hsv
    hdf', ?_⟩
  by_cases h0 : reg s.data .rax = 0
  · exact .inl h0
  obtain ⟨hHd, hal⟩ := hH h0
  -- the block's bytes were the library's
  have hin : ∀ q, InRange (reg s.data .rax) (reg st.data .rdi).toNat q → Call.own g q := fun q hq ↦ by
    have h := ((hHd.2.2.1 _ hq).1).resolve_right id
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
  refine .inr ⟨⟨h0, hpos, hHd.2.2.2.1, hHd.2.2.2.2.1, hsz _ _ _ _ _ hHd, fun q hq hr ↦ hnot g hok q hr (hin q hq),
    (Nat.lt_of_lt_of_le hHd.2.2.2.2.2.1 (by decide)), fun q hq hho ↦ ?_, fun x hx i hi hq ↦ hgot x hx i hi (hin _ hq)⟩, hal⟩
  have hmq := hHd.2.2.2.1 _ hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hmq
  have := hhk q hho (hhole q hho)
  rw [Option.isNone_iff_eq_none] at this
  rw [this] at hmq
  exact absurd hmq (by simp)

/-- **After `malloc`'s move the walk goes on at the thread's own state** (`ClaimCall.alloc`'s `malloc` case, with
`moves_malloc`'s end): with the blocks then held, `short` and the host's cause (`Host.refuses`) given at a null answer
only (`hshort`, `href`; `NullAt` holds of no block handed out, `malloc`'s entry being no `posix_memalign`'s). -/
theorem go_malloc {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)}
    {st l : MachineState} {short : Prop} {on : Option OnceRun}
    {G : List (BitVec 64 × Nat) → Option OnceRun → MachineState → Prop}
    (back : ∀ st' bs', CallBack S S' R W m bs (fun _ ↦ False) st st' →
      (reg st'.data .rax = 0 ∧ bs' = bs ∧ Host.refuses ∨
        NewBlock S R W m bs st'.data.dmem (reg st'.data .rax) (reg st.data .rdi).toNat ∧
          MallocAligned (reg st.data .rdi).toNat (reg st'.data .rax) ∧
          bs' = (reg st'.data .rax, (reg st.data .rdi).toNat) :: bs) → (NullAt st st' → short) → G bs' on st')
    (hpc : st.pc = Kraken.label! "malloc") (hne : Kraken.label! "malloc" ≠ Kraken.label! "posix_memalign")
    (hcb : CallBack S S' R W m bs (fun _ ↦ False) st l)
    (hr : reg l.data .rax = 0 ∨ NewBlock S R W m bs l.data.dmem (reg l.data .rax) (reg st.data .rdi).toNat ∧
      MallocAligned (reg st.data .rdi).toNat (reg l.data .rax))
    (hshort : reg l.data .rax = 0 → short) (href : reg l.data .rax = 0 → Host.refuses) : ∃ bs', G bs' on l := by
  rcases hr with h0 | ⟨hnb, hal⟩
  · exact ⟨bs, back l bs hcb (.inl ⟨h0, rfl, href h0⟩) fun _ ↦ hshort h0⟩
  · refine ⟨_, back l _ hcb (.inr ⟨hnb, hal, rfl⟩) fun hn ↦ ?_⟩
    rcases hn.2 with ⟨-, h0⟩ | ⟨hp, -⟩
    · exact absurd h0 hnb.ne
    · exact absurd (hpc.symm.trans hp) hne

/-- **A claim's `__cxa_thread_atexit_impl` as a move** (the tail call of std's `register`): as `moves_malloc`, the
move ends at a return with EAX `0`, `CallBack` from `st`, or where the library ends the process (`LibAbort`: it had no
memory for the destructor's record). -/
theorem moves_dtor {rt : Runtime} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hS : StartCalls rt Call lib off B K) {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData}
    {bs : List (BitVec 64 × Nat)} {tb : BitVec 64} {st : MachineState} (hh : HeapCall rt S S' m st)
    (hpc : st.pc = Kraken.label! "__cxa_thread_atexit_impl") (hdso : reg st.data .rdx = addrOf dsoHandleWordLabel)
    (hlib : lib st.pc) {g : G} (hok : Call.ok g)
    (hnot : ∀ g, Call.ok g → ∀ q, AllocRd S R W m bs q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ AllocRd S R W m bs q ∧ ¬ Call.own g q)
    {l0 : MachineState} {d : DataMem} (hv : view l0 d = view st d)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q)
    {g' : G} {l : MachineState} {es : List Ent} (hmv : Moves A tb g (l0, d) g' (l, es)) :
    (A).view d es = l.data.dmem ∧
      (CallBack S S' R W m bs (fun _ ↦ False) st l ∧ (reg l.data .rax).setWidth 32 = 0#32 ∨ LibAbort l) := by
  have hpc0 : l0.pc = st.pc := congrArg (·.pc) hv
  have hst : StackOk st.data rt.budget := ProverX64V3Clmul.Runtime.StackOk.mono hh.stack hh.budget
  have hsc : ∀ q, scratchRet st.data rt.budget q → AllocRd S R W m bs q := fun q hq ↦
    .inr (.inr (.inl (hh.sub q ((Site.stackOk_scr hh.stack hh.budget).2 q hq))))
  obtain ⟨-, -, hiff, -⟩ := hS tb g (view st d) ⟨_, by simp [startLabels], hpc⟩
  refine hmv.2 (fun _ x ↦ (A).view d x.2 = x.1.data.dmem ∧
      (CallBack S S' R W m bs (fun _ ↦ False) st x.1 ∧ (reg x.1.data .rax).setWidth 32 = 0#32 ∨ LibAbort x.1))
    (.inl ⟨hpc0 ▸ hlib, ?_⟩)
  show Call.call tb g (view l0 d) _
  rw [hv]
  refine Call.mono _ _ _ _ _
    (fun g'' s (h : (Call.ok g'' → _) ∧ (Call.ok g → Call.ok g'')) ↦ h.1 (h.2 hok)) ?_
  refine Call.ok_keep _ _ _ _ ((hiff _).2 (.inl ⟨⟨hpc, hok, ⟨hst.1, hst.2.1, fun i hi ↦ ?_⟩, hh.df.2, hh.df.1, ?_,
    hdso, ?_⟩, fun g'' s _ _ hfs _ _ _ _ _ _ es hes ↦ ⟨hes.1, .inr hfs.1⟩⟩))
  · show (d.get? (rspOf st.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i)).isSome
    rw [hag _ (hsc _ (inRange_of_lt hi))]
    exact hst.2.2 i hi
  · rintro q (hq | hq | hq)
    · exact hnot g hok q (hsc q hq)
    · exact hq.elim
    · exact (herr q hq).2
  rintro g'' s ⟨hpc', hrsp', hso, hsv, -, hdf', -, hax⟩ hok'' _ es hes
  exact ⟨hes.1, .inl ⟨callBack_of hh hok hok'' hnot (fun q h ↦ (herr q h).1) (fun _ h ↦ .inr h) hag hpc' hrsp' hso
    hsv hdf', hax⟩⟩

/-- **A claim's `calloc` as a move**: as `moves_malloc`, RAX null or a `NewBlock` of `k * s` bytes (RDI times RSI),
aligned as `malloc`'s, all zero. -/
theorem moves_calloc {rt : Runtime} {Al : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt Al Call off B K Img)
    (hlbl : Al.calloc = "calloc")
    (hsz : ∀ g g' m' p n, Handed Call B (fun _ ↦ False) g g' m' p n → p.toNat + n < 2 ^ 64)
    {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {tb : BitVec 64}
    {st : MachineState} (hh : HeapCall rt S S' m st) (hpc : st.pc = Kraken.label! "calloc")
    (hpos : 0 < (reg st.data .rdi).toNat * (reg st.data .rsi).toNat) (hlib : lib st.pc) {g : G} (hok : Call.ok g)
    (hnot : ∀ g, Call.ok g → ∀ q, AllocRd S R W m bs q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ AllocRd S R W m bs q ∧ ¬ Call.own g q)
    (hgot : ∀ x ∈ runtimeSyms, ∀ i < 8, ¬ Call.own g (gotAddr x + BitVec.ofNat 64 i))
    {l0 : MachineState} {d : DataMem} (hv : view l0 d = view st d)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q) (hhole : ∀ q, InHole q → (d.get? q).isNone)
    {g' : G} {l : MachineState} {es : List Ent} (hmv : Moves A tb g (l0, d) g' (l, es)) :
    (A).view d es = l.data.dmem ∧ CallBack S S' R W m bs (fun _ ↦ False) st l ∧
      (reg l.data .rax = 0 ∨
        NewBlock S R W m bs l.data.dmem (reg l.data .rax) ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ∧
        MallocAligned ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) (reg l.data .rax) ∧
        BytesAt l.data.dmem (reg l.data .rax)
          (List.replicate ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) 0)) := by
  have hpc0 : l0.pc = st.pc := congrArg (·.pc) hv
  have hst : StackOk st.data rt.budget := ProverX64V3Clmul.Runtime.StackOk.mono hh.stack hh.budget
  have hsc : ∀ q, scratchRet st.data rt.budget q → AllocRd S R W m bs q := fun q hq ↦
    .inr (.inr (.inl (hh.sub q ((Site.stackOk_scr hh.stack hh.budget).2 q hq))))
  have hheap : HeapPc Al (view st d).pc := .inl (.inr (.inl (by rw [hlbl]; exact hpc)))
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g (view st d) hheap
  refine hmv.2 (fun _ x ↦ (A).view d x.2 = x.1.data.dmem ∧ CallBack S S' R W m bs (fun _ ↦ False) st x.1 ∧
      (reg x.1.data .rax = 0 ∨
        NewBlock S R W m bs x.1.data.dmem (reg x.1.data .rax) ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ∧
        MallocAligned ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) (reg x.1.data .rax) ∧
        BytesAt x.1.data.dmem (reg x.1.data .rax)
          (List.replicate ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) 0)))
    (.inl ⟨hpc0 ▸ hlib, ?_⟩)
  show Call.call tb g (view l0 d) _
  rw [hv]
  refine Call.mono _ _ _ _ _
    (fun g'' s (h : (Call.ok g'' → _) ∧ (Call.ok g → Call.ok g'')) ↦ h.1 (h.2 hok)) ?_
  refine Call.ok_keep _ _ _ _ ((hiff _).2 (.inr (.inr (.inl
    ⟨by rw [hlbl]; exact hpc, hok, ⟨hst.1, hst.2.1, fun i hi ↦ ?_⟩, hh.df.2, hh.df.1, ?_, hpos, ?_⟩))))
  · show (d.get? (rspOf st.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i)).isSome
    rw [hag _ (hsc _ (inRange_of_lt hi))]
    exact hst.2.2 i hi
  · rintro q (hq | hq | hq)
    · exact hnot g hok q (hsc q hq)
    · exact hq.elim
    · exact (herr q hq).2
  rintro g'' s ⟨hpc', hrsp', hso, hsv, hhk, hdf', -, hH⟩ hok'' _ es hes
  refine ⟨hes.1, callBack_of hh hok hok'' hnot (fun q h ↦ (herr q h).1) (fun _ h ↦ .inr h) hag hpc' hrsp' hso hsv
    hdf', ?_⟩
  by_cases h0 : reg s.data .rax = 0
  · exact .inl h0
  obtain ⟨hHd, hal, hz⟩ := hH h0
  -- the block's bytes were the library's
  have hin : ∀ q, InRange (reg s.data .rax) ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) q →
      Call.own g q := fun q hq ↦ by
    have h := ((hHd.2.2.1 _ hq).1).resolve_right id
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
  refine .inr ⟨⟨h0, hpos, hHd.2.2.2.1, hHd.2.2.2.2.1, hsz _ _ _ _ _ hHd, fun q hq hr ↦ hnot g hok q hr (hin q hq),
    (Nat.lt_of_lt_of_le hHd.2.2.2.2.2.1 (by decide)), fun q hq hho ↦ ?_, fun x hx i hi hq ↦ hgot x hx i hi (hin _ hq)⟩, hal,
    fun i hi ↦ by rw [List.getElem_replicate]; exact hz i (by simp only [List.length_replicate] at hi; exact hi)⟩
  have hmq := hHd.2.2.2.1 _ hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hmq
  have := hhk q hho (hhole q hho)
  rw [Option.isNone_iff_eq_none] at this
  rw [this] at hmq
  exact absurd hmq (by simp)

/-- **After `calloc`'s move the walk goes on at the thread's own state** (`ClaimCall.alloc`'s `calloc` case, with
`moves_calloc`'s end), `short` asked at a null answer only. -/
theorem go_calloc {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)}
    {st l : MachineState} {short : Prop} {on : Option OnceRun}
    {G : List (BitVec 64 × Nat) → Option OnceRun → MachineState → Prop}
    (back : ∀ st' bs', CallocBack S S' R W m bs bs' st st' → (NullAt st st' → short) → G bs' on st')
    (hpc : st.pc = Kraken.label! "calloc") (hne : Kraken.label! "calloc" ≠ Kraken.label! "posix_memalign")
    (hcb : CallBack S S' R W m bs (fun _ ↦ False) st l)
    (hr : reg l.data .rax = 0 ∨
      NewBlock S R W m bs l.data.dmem (reg l.data .rax) ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ∧
      MallocAligned ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) (reg l.data .rax) ∧
      BytesAt l.data.dmem (reg l.data .rax) (List.replicate ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) 0))
    (hshort : reg l.data .rax = 0 → short) (href : reg l.data .rax = 0 → Host.refuses) : ∃ bs', G bs' on l := by
  rcases hr with h0 | ⟨hnb, hal, hz⟩
  · exact ⟨bs, back l bs ⟨hcb, .inl ⟨h0, rfl, href h0⟩⟩ fun _ ↦ hshort h0⟩
  · refine ⟨_, back l _ ⟨hcb, .inr ⟨hnb, hal, hz, rfl⟩⟩ fun hn ↦ ?_⟩
    rcases hn.2 with ⟨-, h0⟩ | ⟨hp, -⟩
    · exact absurd h0 hnb.ne
    · exact absurd (hpc.symm.trans hp) hne

omit [Host] in
/-- A word of `n` bytes is below `256 ^ n`. -/
theorem wordOf_lt_pow (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt_pow d a n
    have hb : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat < 256 := UInt8.toNat_lt _
    simp only [wordOf, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at ih ⊢
    rw [Nat.pow_succ]
    have h1 := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ hb)
    omega

/-- **A claim's `posix_memalign` as a move**: as `moves_malloc`, the out word (the 8 bytes at RDI, the claim's to
write, data memory apart from the GOT slots) written by the call (`CallBack` with those bytes); EAX nonzero, or EAX
`0` and the out word holding a `NewBlock` of RDX bytes aligned to RSI. Unlike `malloc`'s, the answer is not RAX: the
block is not at `0` by `Handed`. -/
theorem moves_memalign {rt : Runtime} {Al : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt Al Call off B K Img)
    (hlbl : Al.posixMemalign = "posix_memalign")
    (hsz : ∀ g g' m' p n, Handed Call B (fun _ ↦ False) g g' m' p n → p.toNat + n < 2 ^ 64)
    {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)} {tb : BitVec 64}
    {st : MachineState} (hh : HeapCall rt S S' m st) (hpc : st.pc = Kraken.label! "posix_memalign")
    (halign : ∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k) (hpos : 0 < (reg st.data .rdx).toNat)
    (hnw : NoWrap (reg st.data .rdi) 8)
    (hout : ∀ q, InRange (reg st.data .rdi) 8 q → AllocWr S W m bs q ∧ ¬ scratchRet st.data S' q)
    (hmap : Mapped st.data.dmem (reg st.data .rdi) 8) (hga : GotApart (reg st.data .rdi) 8)
    (hlib : lib st.pc) {g : G} (hok : Call.ok g)
    (hnot : ∀ g, Call.ok g → ∀ q, AllocRd S R W m bs q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ AllocRd S R W m bs q ∧ ¬ Call.own g q)
    (hgot : ∀ x ∈ runtimeSyms, ∀ i < 8, ¬ Call.own g (gotAddr x + BitVec.ofNat 64 i))
    {l0 : MachineState} {d : DataMem} (hv : view l0 d = view st d)
    (hag : ∀ q, AllocRd S R W m bs q → d.get? q = st.data.dmem.get? q) (hhole : ∀ q, InHole q → (d.get? q).isNone)
    {g' : G} {l : MachineState} {es : List Ent} (hmv : Moves A tb g (l0, d) g' (l, es)) :
    (A).view d es = l.data.dmem ∧ CallBack S S' R W m bs (InRange (reg st.data .rdi) 8) st l ∧
      ((reg l.data .rax).setWidth 32 ≠ 0 ∨ (reg l.data .rax).setWidth 32 = 0 ∧ ∃ p : BitVec 64,
        WordAt l.data.dmem (reg st.data .rdi) 8 p.toNat ∧ NewBlock S R W m bs l.data.dmem p (reg st.data .rdx).toNat ∧
        p.toNat % (reg st.data .rsi).toNat = 0) := by
  have hpc0 : l0.pc = st.pc := congrArg (·.pc) hv
  have hst : StackOk st.data rt.budget := ProverX64V3Clmul.Runtime.StackOk.mono hh.stack hh.budget
  have hsc : ∀ q, scratchRet st.data rt.budget q → AllocRd S R W m bs q := fun q hq ↦
    .inr (.inr (.inl (hh.sub q ((Site.stackOk_scr hh.stack hh.budget).2 q hq))))
  -- the out word is the claim's
  have hwr : ∀ q, InRange (reg st.data .rdi) 8 q → AllocRd S R W m bs q := fun q hq ↦ by
    rcases (hout q hq).1 with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
  have hheap : HeapPc Al (view st d).pc := .inl (.inr (.inr (.inr (by rw [hlbl]; exact hpc))))
  obtain ⟨-, -, hiff, -⟩ := hA.2.2 tb g (view st d) hheap
  refine hmv.2 (fun _ x ↦ (A).view d x.2 = x.1.data.dmem ∧
      CallBack S S' R W m bs (InRange (reg st.data .rdi) 8) st x.1 ∧
      ((reg x.1.data .rax).setWidth 32 ≠ 0 ∨ (reg x.1.data .rax).setWidth 32 = 0 ∧ ∃ p : BitVec 64,
        WordAt x.1.data.dmem (reg st.data .rdi) 8 p.toNat ∧
        NewBlock S R W m bs x.1.data.dmem p (reg st.data .rdx).toNat ∧ p.toNat % (reg st.data .rsi).toNat = 0))
    (.inl ⟨hpc0 ▸ hlib, ?_⟩)
  show Call.call tb g (view l0 d) _
  rw [hv]
  refine Call.mono _ _ _ _ _
    (fun g'' s (h : (Call.ok g'' → _) ∧ (Call.ok g → Call.ok g'')) ↦ h.1 (h.2 hok)) ?_
  refine Call.ok_keep _ _ _ _ ((hiff _).2 (.inr (.inr (.inr (.inr
    ⟨by rw [hlbl]; exact hpc, hok, ⟨hst.1, hst.2.1, fun i hi ↦ ?_⟩, hh.df.2, hh.df.1, ?_,
      ⟨halign, fun i hi ↦ ?_, hnw, fun q hq hs ↦ (hout q hq).2 ((Site.stackOk_scr hh.stack hh.budget).2 q hs), hga,
        hpos⟩, ?_⟩)))))
  · show (d.get? (rspOf st.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i)).isSome
    rw [hag _ (hsc _ (inRange_of_lt hi))]
    exact hst.2.2 i hi
  · rintro q (hq | hq | hq | hq)
    · exact hnot g hok q (hsc q hq)
    · exact hq.elim
    · exact hnot g hok q (hwr q hq)
    · exact (herr q hq).2
  · show (d.get? (reg st.data .rdi + BitVec.ofNat 64 i)).isSome
    rw [hag _ (hwr _ (inRange_of_lt hi))]
    exact hmap i hi
  rintro g'' s ⟨hpc', hrsp', hso, hsv, hhk, hdf', -, hH⟩ hok'' _ es hes
  have hcb : CallBack S S' R W m bs (InRange (reg st.data .rdi) 8) st s :=
    callBack_of hh hok hok'' hnot (fun q h ↦ (herr q h).1) (fun _ h ↦ h) hag hpc' hrsp' hso hsv hdf'
  refine ⟨hes.1, hcb, ?_⟩
  by_cases h0 : (reg s.data .rax).setWidth 32 = 0
  swap
  · exact .inl h0
  obtain ⟨hHd, hal⟩ := hH h0
  -- the view's registers are the walk's
  replace hHd : Handed Call B (fun _ ↦ False) g g'' s.data (BitVec.ofNat 64 (wordOf s.data.dmem (reg st.data .rdi) 8))
      (reg st.data .rdx).toNat := hHd
  replace hal : (BitVec.ofNat 64 (wordOf s.data.dmem (reg st.data .rdi) 8)).toNat % (reg st.data .rsi).toNat = 0 :=
    hal
  -- the block at the out word: its bytes were the library's
  have hin : ∀ q, InRange (BitVec.ofNat 64 (wordOf s.data.dmem (reg st.data .rdi) 8)) (reg st.data .rdx).toNat q →
      Call.own g q := fun q hq ↦ by
    have h := ((hHd.2.2.1 _ hq).1).resolve_right id
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
  have hw8 : (BitVec.ofNat 64 (wordOf s.data.dmem (reg st.data .rdi) 8)).toNat =
      wordOf s.data.dmem (reg st.data .rdi) 8 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)
  refine .inr ⟨h0, _, ⟨fun i hi ↦ hcb.mapped _ (hwr _ (inRange_of_lt hi)) (hmap i hi), hw8.symm⟩,
    ⟨hHd.2.2.2.2.2.2, hpos, hHd.2.2.2.1, hHd.2.2.2.2.1, hsz _ _ _ _ _ hHd,
      fun q hq hr ↦ hnot g hok q hr (hin q hq), (Nat.lt_of_lt_of_le hHd.2.2.2.2.2.1 (by decide)), fun q hq hho ↦ ?_,
      fun x hx i hi hq ↦ hgot x hx i hi (hin _ hq)⟩, hal⟩
  · have hmq := hHd.2.2.2.1 _ hq
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hmq
    have := hhk q hho (hhole q hho)
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hmq
    exact absurd hmq (by simp)

/-- **After `posix_memalign`'s move the walk goes on at the thread's own state** (`ClaimCall.alloc`'s
`posix_memalign` case, with `moves_memalign`'s end), `short` asked at a refusal (EAX nonzero) only: a `NullAt` with
EAX `0` would be a return of `malloc`, `calloc` or `realloc`, whose entries are not `posix_memalign`'s. -/
theorem go_memalign {S S' : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)}
    {st l : MachineState} {short : Prop} {on : Option OnceRun}
    {G : List (BitVec 64 × Nat) → Option OnceRun → MachineState → Prop}
    (back : ∀ st' bs', CallBack S S' R W m bs (InRange (reg st.data .rdi) 8) st st' →
      ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ bs' = bs ∧ Host.refuses ∨
        (reg st'.data .rax).setWidth 32 = 0 ∧ ∃ p : BitVec 64, WordAt st'.data.dmem (reg st.data .rdi) 8 p.toNat ∧
          NewBlock S R W m bs st'.data.dmem p (reg st.data .rdx).toNat ∧ p.toNat % (reg st.data .rsi).toNat = 0 ∧
          bs' = (p, (reg st.data .rdx).toNat) :: bs) → (NullAt st st' → short) → G bs' on st')
    (hpc : st.pc = Kraken.label! "posix_memalign")
    (hm : Kraken.label! "malloc" ≠ Kraken.label! "posix_memalign")
    (hc : Kraken.label! "calloc" ≠ Kraken.label! "posix_memalign")
    (hre : Kraken.label! "realloc" ≠ Kraken.label! "posix_memalign")
    (hcb : CallBack S S' R W m bs (InRange (reg st.data .rdi) 8) st l)
    (hr : (reg l.data .rax).setWidth 32 ≠ 0 ∨ (reg l.data .rax).setWidth 32 = 0 ∧ ∃ p : BitVec 64,
      WordAt l.data.dmem (reg st.data .rdi) 8 p.toNat ∧ NewBlock S R W m bs l.data.dmem p (reg st.data .rdx).toNat ∧
      p.toNat % (reg st.data .rsi).toNat = 0)
    (hshort : (reg l.data .rax).setWidth 32 ≠ 0 → short) (href : (reg l.data .rax).setWidth 32 ≠ 0 → Host.refuses) :
    ∃ bs', G bs' on l := by
  rcases hr with h0 | ⟨h0, p, hw, hnb, hal⟩
  · exact ⟨bs, back l bs hcb (.inl ⟨h0, rfl, href h0⟩) fun _ ↦ hshort h0⟩
  · refine ⟨_, back l _ hcb (.inr ⟨h0, p, hw, hnb, hal, rfl⟩) fun hn ↦ ?_⟩
    rcases hn.2 with ⟨hp | hp | hp, -⟩ | ⟨-, h1⟩
    · exact absurd (hp.symm.trans hpc) hm
    · exact absurd (hp.symm.trans hpc) hc
    · exact absurd (hp.symm.trans hpc) hre
    · exact absurd h0 h1

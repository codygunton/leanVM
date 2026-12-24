module

public import ProverX64V3Clmul.Runtime.Common

/-!
# What a run does to the runtime, between two states

`RtPost` relates the states at a runtime call's entry and return: the runtime's invariant, its
live blocks and GOT slots in the new memory, and where memory may have changed. A function that
calls the runtime several times, and writes its own stack between the calls, relates its entry to
each later state the same way, without the registers: `Frame rt σ σ' W G m m'` says that memory
changed only where the runtime owned it in `σ`, in `W` (the caller's writes and the calls' scratch
stacks), in `G` (the blocks given to the runtime) and where it was not data memory, and that the
runtime is in state `σ'` in `m'`.

- `Frame.of_post`: a call's `RtPost`.
- `Frame.of_writes`: the caller's own writes, on the stack its runtime precondition keeps apart.
- `Frame.of_heap_writes`: writes to memory the runtime does not own, off its GOT slots.
- `Frame.trans`, `Frame.mono`, `Frame.congr`: chaining, weakening, and memory equal.
- `Frame.get_eq`: a byte outside all of it keeps its value.
- `RtPre.of_frame`: the runtime's precondition at a later state, with the same RSP;
  `RtPre.of_frame_below`: with RSP lower.
- `Frame.stack_writes`: the caller's writes on its entry's stack, after a run from the entry.
- `RtPost.of_frame`: at the function's return, its own `RtPost`.
- `malloc_call`, `calloc_call`, `posix_memalign_call`, `memset_call`, `memcpy_call`, `free_call`:
  a call of the C function (`free` on a live block), as a `Frame` from the
  call's entry.
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- **A run's effect on the runtime**, from `m` in the runtime's state `σ` to `m'` in `σ'`: the
mapped bytes kept; the runtime's invariant, live blocks and GOT slots for `σ'` in `m'`; memory
changed only where `σ` owned it, in `W`, in `G` and where it was unmapped; and the runtime owns
only what it owned, what was unmapped, and `G`. -/
def Frame [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (W G : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  Kept m.dmem m'.dmem ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ W p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem

end

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' σ1 σ2 : RtState} {W W' W1 W2 G G' G1 G2 : BitVec 64 → Prop}
  {m m' m1 m2 m0 : MachineData}

omit [Kraken.Labels] in
theorem not_isNone_of_isSome {o : Option UInt8} (h : o.isSome = true) : ¬ o.isNone = true := by
  cases o <;> simp_all

omit [Kraken.Labels] in
theorem isNone_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64}
    (h : (d'.get? p).isNone = true) : (d.get? p).isNone = true := by
  cases hd : d.get? p with
  | none => rfl
  | some _ => exact absurd h (not_isNone_of_isSome (hk p (by rw [hd]; rfl)))

/-- A call's `RtPost` is a `Frame`, its scratch stack the writes. -/
theorem Frame.of_post {S : Nat} (h : RtPost rt S σ σ' G m m') : Frame rt σ σ' (scratch m S) G m m' :=
  ⟨h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **The caller's own writes**, in `W` inside the stack that its runtime precondition keeps apart
from the runtime: the runtime's state is unchanged. -/
theorem Frame.of_writes {T : Nat} (h : RtPre rt T σ m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → scratchRet m T p) :
    Frame rt σ σ W (fun _ ↦ False) m m' := by
  obtain ⟨-, hinv, hla, hsc, hgs, hgo⟩ := h
  exact ⟨hk, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hsc p (hW p h) hp,
    LiveApart.of_kept hla hk, fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun p hp ↦ .inl hp,
    GotSlots.of_sameOutside hgs hw fun l hl i hi h ↦ hgo l hl i hi (hW _ h)⟩

/-- **Writes to memory the runtime does not own**, none to its GOT slots (a handed-out block's
bytes): the runtime's state is unchanged. -/
theorem Frame.of_heap_writes (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem)
    (hgs : GotSlots σ m.dmem) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W (fun _ ↦ False) m m' :=
  ⟨hk, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp, LiveApart.of_kept hla hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun _ hp ↦ .inl hp,
    GotSlots.of_sameOutside hgs hw hgot⟩

/-- No run: the runtime's state as the precondition has it. -/
theorem Frame.refl {T : Nat} (h : RtPre rt T σ m) : Frame rt σ σ W G m m :=
  ⟨fun _ h ↦ h, h.2.1, h.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h.2.2.2.2.1⟩

theorem Frame.congr (h : Frame rt σ σ' W G m m1) (hd : m2.dmem = m1.dmem) : Frame rt σ σ' W G m m2 := by
  unfold Frame at *
  rw [hd]
  exact h

theorem Frame.mono (h : Frame rt σ σ' W G m m') (hW : ∀ p, W p → W' p) (hG : ∀ p, G p → G' p) :
    Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (hW p h))
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

/-- **Two runs in turn.** -/
theorem Frame.trans (h1 : Frame rt σ σ1 W1 G1 m m1) (h2 : Frame rt σ1 σ2 W2 G2 m1 m2) :
    Frame rt σ σ2 (fun p ↦ W1 p ∨ W2 p) (fun p ↦ G1 p ∨ G2 p) m m2 := by
  obtain ⟨hk1, -, -, hs1, ho1, -⟩ := h1
  obtain ⟨hk2, hinv, hla, hs2, ho2, hgs⟩ := h2
  refine ⟨fun p hp ↦ hk2 p (hk1 p hp), hinv, hla, fun p hp ↦ ?_, fun p hp ↦ ?_, hgs⟩
  · refine (hs2 p fun h ↦ hp ?_).trans (hs1 p fun h ↦ hp ?_)
    · rcases h with h | h | h | h
      · rcases ho1 p h with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inl (.inr h)))
      · exact .inr (.inr (.inr (isNone_of_kept hk1 h)))
    · rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inr h))
  · rcases ho2 p hp with h | h | h
    · rcases ho1 p h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inl (isNone_of_kept hk1 h))
    · exact .inr (.inr (.inr h))

/-- A mapped byte that neither the runtime owned, nor the writes, nor the gifts cover keeps its
value. -/
theorem Frame.get_eq (h : Frame rt σ σ' W G m m') {a : BitVec 64} (ho : ¬ σ.own a) (hw : ¬ W a)
    (hg : ¬ G a) (hm : (m.dmem.get? a).isSome = true) : m'.dmem.get? a = m.dmem.get? a :=
  h.2.2.2.1 a fun h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact ho h'
    · exact hw h'
    · exact hg h'
    · exact not_isNone_of_isSome hm h'

/-! ## Addresses as numbers -/

omit [Kraken.Labels] in
theorem toNat_sub_of_le {r : BitVec 64} {S : Nat} (h : S ≤ r.toNat) :
    (r - BitVec.ofNat 64 S).toNat = r.toNat - S := by
  have := r.isLt
  have hS : S % 2 ^ 64 = S := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hS]
  omega

omit [Kraken.Labels] in
theorem toNat_add_of_lt {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have hi : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hi, Nat.mod_eq_of_lt h]

omit [Kraken.Labels] in
/-- The `S + 8` bytes below `r - S` and its return address, as numbers. -/
theorem scratchRet_iff {m : MachineData} {S : Nat} (hS : S ≤ (rspOf m).toNat)
    (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) {p : BitVec 64} :
    scratchRet m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_of_le hS]; omega), toNat_sub_of_le hS]
  omega

omit [Kraken.Labels] in
/-- The `S` bytes below RSP, as numbers. -/
theorem scratch_iff {m : MachineData} {S : Nat} (hS : S ≤ (rspOf m).toNat) {p : BitVec 64} :
    scratch m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_of_le hS]; have := (rspOf m).isLt; omega), toNat_sub_of_le hS]
  omega

omit [Kraken.Labels] in
/-- `InRange` at an address whose number is known. -/
theorem inRange_num {a p : BitVec 64} {n A : Nat} (ha : a.toNat = A) (h : A + n ≤ 2 ^ 64) :
    InRange a n p ↔ A ≤ p.toNat ∧ p.toNat < A + n := by
  rw [inRange_iff (by omega), ha]

omit [Kraken.Labels] in
/-- A byte of the `n` from `a` is `a` plus its offset. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

omit [Kraken.Labels] in
theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *
  omega

omit [Kraken.Labels] in
/-- The return address of a stack with `S` bytes below it. -/
theorem StackOk.zero {m : MachineData} {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  obtain ⟨hS, htop, hmap⟩ := h
  refine ⟨Nat.zero_le _, htop, fun i hi ↦ ?_⟩
  have := hmap (S + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  rwa [BitVec.sub_zero]

omit [Kraken.Labels] in
/-- `n > 0` bytes off a call's stack are apart from its return address. -/
theorem apart_ret_of_not_scratchRet {m : MachineData} {S : Nat} (hst : StackOk m S)
    {a : BitVec 64} {n : Nat} (hN : NoWrap a n) (hn : 0 < n)
    (h : ∀ i < n, ¬ scratchRet m S (a + BitVec.ofNat 64 i)) : Apart a n (rspOf m) 8 := by
  obtain ⟨hS, htop, -⟩ := hst
  unfold Apart
  unfold NoWrap at hN
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases ha : a.toNat ≤ (rspOf m).toNat
  · refine h ((rspOf m).toNat - a.toNat) (by omega) ?_
    rw [scratchRet_iff hS htop, toNat_add_of_lt (by omega)]
    omega
  · refine h 0 hn ?_
    rw [scratchRet_iff hS htop, BitVec.add_zero]
    omega

/-- **The runtime's precondition after a run**: at a state with `m0`'s RSP, with `S` of `m0`'s
`T` bytes of stack, where the gifts are off `m0`'s stack. -/
theorem RtPre.of_frame {T S : Nat} (h : RtPre rt T σ m0) (hf : Frame rt σ σ' W G m0 m)
    (hr : rspOf m = rspOf m0) (hS : S ≤ T) (hG : ∀ p, G p → ¬ scratchRet m0 T p) :
    RtPre rt S σ' m := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs⟩ := hf
  have hin : ∀ p, scratchRet m S p → scratchRet m0 T p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 T p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨by rw [hr]; omega, by rw [hr]; omega, fun i hi ↦ hk _ (hmap0 _ ?_)⟩, hinv, hla,
    fun p hp ho' ↦ ?_, hgs, fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  · rw [scratchRet_iff hT htop, hr, toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega),
      toNat_sub_of_le (by omega)]
    omega
  · have hp0 := hin p hp
    rcases ho p ho' with h | h | h
    · exact hsc p hp0 h
    · exact not_isNone_of_isSome (hmap0 p hp0) h
    · exact hG p h hp0

/-- **The runtime's precondition after a run, deeper in the stack**: at a state `j` bytes below
`m0`'s RSP, with `S` of the `T - j` bytes of `m0`'s stack below it, where the gifts are off the
new call's stack. -/
theorem RtPre.of_frame_below {T S j : Nat} (h : RtPre rt T σ m0) (hf : Frame rt σ σ' W G m0 m)
    (hr : (rspOf m).toNat + j = (rspOf m0).toNat) (hS : S + j ≤ T)
    (hG : ∀ p, G p → ¬ scratchRet m S p) : RtPre rt S σ' m := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs⟩ := hf
  have hin : ∀ p, scratchRet m S p → scratchRet m0 T p := fun p hp ↦ by
    rw [scratchRet_iff (by omega) (by omega)] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 T p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨by omega, by omega, fun i hi ↦ hk _ (hmap0 _ (hin _ ?_))⟩, hinv, hla,
    fun p hp ho' ↦ ?_, hgs, fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  · rw [scratchRet_iff (by omega) (by omega),
      toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega)]
    omega
  · have hp0 := hin p hp
    rcases ho p ho' with h | h | h
    · exact hsc p hp0 h
    · exact not_isNone_of_isSome (hmap0 p hp0) h
    · exact hG p h hp

/-- The bytes of the stack `RtPre` gives are data memory. -/
theorem RtPre.scratchRet_mapped {T : Nat} (h : RtPre rt T σ m) {p : BitVec 64}
    (hp : scratchRet m T p) : (m.dmem.get? p).isSome = true := by
  obtain ⟨⟨-, -, hmap⟩, -⟩ := h
  unfold scratchRet InRange at hp
  have := hmap _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [Kraken.Labels] in
/-- A callee's scratch stack `j` bytes below `m0`'s RSP, of `S` of `m0`'s `T` bytes, is on `m0`'s
stack. -/
theorem scratch_below {T S j : Nat} (hT : T ≤ (rspOf m0).toNat)
    (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64) (hr : (rspOf m).toNat + j = (rspOf m0).toNat)
    (hS : S + j ≤ T) {p : BitVec 64} (h : scratch m S p) : scratchRet m0 T p := by
  rw [scratch_iff (by omega)] at h
  rw [scratchRet_iff hT htop]
  omega

/-- **The caller's writes on its entry's stack, after a run**: after a `Frame` from `m0`, writes in
`V`, on `m0`'s stack and apart from the gifts, leave the runtime's state as it is. -/
theorem Frame.stack_writes {T : Nat} {V : BitVec 64 → Prop} (h0 : RtPre rt T σ m0)
    (hf : Frame rt σ σ1 W G m0 m) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem V)
    (hV : ∀ p, V p → scratchRet m0 T p) (hG : ∀ p, G p → ¬ V p) :
    Frame rt σ1 σ1 V (fun _ ↦ False) m m' := by
  have hown : ∀ p, V p → ¬ σ1.own p := fun p hp ho ↦ by
    rcases hf.2.2.2.2.1 p ho with h | h | h
    · exact h0.2.2.2.1 p (hV p hp) h
    · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 (hV p hp)) h
    · exact hG p h hp
  exact Frame.of_heap_writes hf.2.1 hf.2.2.1 hf.2.2.2.2.2 hk hw hown
    fun l hl i hi h ↦ h0.2.2.2.2.2 l hl i hi (hV _ h)

/-- **At the function's return**: its `RtPost`, with the callee-saved registers kept and every write
on its scratch stack. -/
theorem RtPost.of_frame {S : Nat}
    (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Frame rt σ σ' W G m m') (hW : ∀ p, W p → scratch m S p) : RtPost rt S σ σ' G m m' :=
  ⟨⟨hs, hf.1⟩, hf.2.1, hf.2.2.1, fun p hp ↦ hf.2.2.2.1 p fun h ↦ hp (by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (hW p h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))), hf.2.2.2.2.1, hf.2.2.2.2.2⟩

end

public section
variable {rt : Runtime} {σ : RtState}

/-- **A call of `malloc`**: from `malloc`'s entry with the runtime's precondition, `malloc` returns,
the callee-saved registers and the direction flag kept, its effect a `Frame` from the entry; RAX
null with the live blocks unchanged, or a block of RDI's bytes handed out (`Handed`) and live. -/
theorem malloc_call [Host] {S : Nat} (hmal : MallocSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "malloc") (hpre : RtPre rt S σ st.data)
    (hdf : st.data.df = false) (hn : 0 < (reg st.data .rdi).toNat)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      Saved st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (fun _ ↦ False) st.data st'.data →
      ((reg st'.data .rax = 0 ∧ σ'.live = σ.live) ∨ (reg st'.data .rax ≠ 0 ∧
        Handed S σ σ' (fun _ ↦ False) st.data st'.data (reg st'.data .rax)
          (reg st.data .rdi).toNat ∧
        σ'.live = (reg st'.data .rax, (reg st.data .rdi).toNat) :: σ.live)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  Eventually.bind (Spec.apply (hmal σ) hpc ⟨hpre, hn, hdf⟩)
    fun st' ⟨h1, h2, ⟨⟨σ', hpost, ha, _⟩, h4⟩⟩ ↦ cont st' σ' h1 h2 hpost.1 h4 (Frame.of_post hpost)
      (ha.imp id fun ⟨a, b, _, c⟩ ↦ ⟨a, b, c⟩)

/-- **A call of `memset`** on `n` bytes at `a`, none the runtime's, off the GOT slots and the
callee's stack: `memset` returns, the callee-saved registers and the direction flag kept, the bytes
`RSI`'s low byte, its effect a `Frame` from the entry writing the scratch stack and the bytes. -/
theorem memset_call [Host] {S : Nat} (hms : MemsetSpec S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "memset") (hpre : RtPre rt S σ st.data)
    (hdf : st.data.df = false) (hM : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hN : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat) (hn : 0 < (reg st.data .rdx).toNat)
    (hap : ∀ i < (reg st.data .rdx).toNat,
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hown : ∀ i < (reg st.data .rdx).toNat, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) (reg st.data .rdx).toNat)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → st'.data.df = false →
      Frame rt σ σ (fun p ↦ scratch st.data S p ∨
        InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) (fun _ ↦ False) st.data st'.data →
      BytesAt st'.data.dmem (reg st.data .rdi)
        (List.replicate (reg st.data .rdx).toNat (UInt8.ofNat (reg st.data .rsi).toNat)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hin : ∀ {p}, InRange (reg st.data .rdi) (reg st.data .rdx).toNat p →
      ¬ scratchRet st.data S p := fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact hap i hi
  refine Eventually.bind (Spec.apply hms hpc ⟨⟨StackOk.zero hpre.1, hM, hN,
      apart_ret_of_not_scratchRet hpre.1 hN hn hap⟩, hpre.1, hdf⟩)
    fun st' ⟨h1, h2, hup, hdf'⟩ ↦ ?_
  obtain ⟨⟨d, ⟨-, hb, hs, hsv⟩, hsd⟩, hk⟩ := hup
  have hso : SameOutside st.data.dmem st'.data.dmem (fun p ↦ scratch st.data S p ∨
      InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) :=
    fun p hp ↦ (hsd p fun h ↦ hp (.inl h)).trans (hs p fun h ↦ hp (.inr h))
  refine cont st' h1 h2 (fun r hr ↦ hsv.1 r hr) hdf'
    (Frame.of_heap_writes hpre.2.1 hpre.2.2.1 hpre.2.2.2.2.1 hk hso ?_ ?_) fun i hi ↦ ?_
  · rintro p (h | h)
    · exact hpre.2.2.2.1 p (scratchRet_of_scratch h)
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hown i hi
  · rintro l hl i hi (h | h)
    · exact hpre.2.2.2.2.2 l hl i hi (scratchRet_of_scratch h)
    · exact hgot l hl i hi h
  · rw [← hb i hi]
    refine hsd _ fun h ↦ hin ?_ (scratchRet_of_scratch h)
    exact ProverX64V3Clmul.Runtime.inRange_add (by omega) (by simpa using hi)

/-- **A call of `memcpy`** of `n` bytes from `s` to `a`, apart, the destination none the runtime's
and off the GOT slots and the callee's stack: `memcpy` returns, the callee-saved registers and the
direction flag kept, the destination the source's bytes, its effect a `Frame` from the entry writing
the scratch stack and the destination. -/
theorem memcpy_call [Host] {S : Nat} (hmc : MemcpySpec S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "memcpy") (hpre : RtPre rt S σ st.data)
    (hdf : st.data.df = false) (hM : Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hN : NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat) (hn : 0 < (reg st.data .rdx).toNat)
    (hsM : Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hsN : NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat)
    (hds : Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi)
      (reg st.data .rdx).toNat)
    (hap : ∀ i < (reg st.data .rdx).toNat,
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hown : ∀ i < (reg st.data .rdx).toNat, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) (reg st.data .rdx).toNat)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → st'.data.df = false →
      Frame rt σ σ (fun p ↦ scratch st.data S p ∨
        InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) (fun _ ↦ False) st.data st'.data →
      BytesAt st'.data.dmem (reg st.data .rdi)
        (bytesOf st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hin : ∀ {p}, InRange (reg st.data .rdi) (reg st.data .rdx).toNat p →
      ¬ scratchRet st.data S p := fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
    exact hap i hi
  refine Eventually.bind (Spec.apply hmc hpc ⟨⟨StackOk.zero hpre.1, hM, hsM, hN, hsN, hds,
      apart_ret_of_not_scratchRet hpre.1 hN hn hap⟩, hpre.1, hdf⟩)
    fun st' ⟨h1, h2, hup, hdf'⟩ ↦ ?_
  obtain ⟨⟨d, ⟨-, hb, hs, hsv⟩, hsd⟩, hk⟩ := hup
  have hso : SameOutside st.data.dmem st'.data.dmem (fun p ↦ scratch st.data S p ∨
      InRange (reg st.data .rdi) (reg st.data .rdx).toNat p) :=
    fun p hp ↦ (hsd p fun h ↦ hp (.inl h)).trans (hs p fun h ↦ hp (.inr h))
  refine cont st' h1 h2 (fun r hr ↦ hsv.1 r hr) hdf'
    (Frame.of_heap_writes hpre.2.1 hpre.2.2.1 hpre.2.2.2.2.1 hk hso ?_ ?_) fun i hi ↦ ?_
  · rintro p (h | h)
    · exact hpre.2.2.2.1 p (scratchRet_of_scratch h)
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hown i hi
  · rintro l hl i hi (h | h)
    · exact hpre.2.2.2.2.2 l hl i hi (scratchRet_of_scratch h)
    · exact hgot l hl i hi h
  · rw [← hb i hi]
    refine hsd _ fun h ↦ hin ?_ (scratchRet_of_scratch h)
    exact ProverX64V3Clmul.Runtime.inRange_add (by omega)
      (by simpa only [bytesOf, List.length_map, List.length_range] using hi)

/-- **A call of `posix_memalign`** with the out word at RDI off the runtime's memory, the callee's
stack and the GOT slots, an alignment `2 ^ k`, `k ≥ 3`: it returns, the callee-saved registers and
the direction flag kept, its effect a `Frame` from the entry that writes the out word and gives the
runtime nothing (`NoGift`); EAX `0`, the
out word a block of RDX's bytes handed out, aligned and live, or EAX not `0` and the live blocks
unchanged. -/
theorem posix_memalign_call [Host] {S : Nat} (hpm : PosixMemalignSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "posix_memalign")
    (hpre : RtPre rt S σ st.data) (hdf : st.data.df = false)
    (hal : ∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k)
    (hM : Mapped st.data.dmem (reg st.data .rdi) 8) (hN : NoWrap (reg st.data .rdi) 8)
    (hout : ∀ i < 8, ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i) ∧
      ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (hgot : GotApart (reg st.data .rdi) 8) (hn : 0 < (reg st.data .rdx).toNat)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      Saved st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (fun p ↦ scratch st.data S p ∨ InRange (reg st.data .rdi) 8 p) (fun _ ↦ False)
        st.data st'.data →
      ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64,
          WordAt st'.data.dmem (reg st.data .rdi) 8 q.toNat ∧
          Handed S σ σ' (fun _ ↦ False) st.data st'.data q (reg st.data .rdx).toNat ∧
          q.toNat % (reg st.data .rsi).toNat = 0 ∧
          σ'.live = (q, (reg st.data .rdx).toNat) :: σ.live) ∨
        ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ σ'.live = σ.live) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  Eventually.bind (Spec.apply (hpm σ) hpc ⟨hpre, hal, hM, hN, hout, hgot, hn, hdf⟩)
    fun st' ⟨h1, h2, ⟨σ', ha, _⟩, h4⟩ ↦ by
      rcases ha with ⟨he, q, hpost, hng, hw, hh, hq, hl⟩ | ⟨he, hpost, hl⟩
      · have hf := Frame.of_post hpost
        refine cont st' σ' h1 h2 hpost.1 h4 ⟨hf.1, hf.2.1, hf.2.2.1, fun p hp ↦
          hf.2.2.2.1 p fun h ↦ hp (by
            rcases h with h | h | h | h
            · exact .inl h
            · exact .inr (.inl (.inl h))
            · exact .inr (.inl (.inr h))
            · exact .inr (.inr (.inr h))), fun p hp ↦ ?_, hf.2.2.2.2.2⟩
          (.inl ⟨he, q, hw, hh, hq, hl⟩)
        rcases hng p hp with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact cont st' σ' h1 h2 hpost.1 h4 ((Frame.of_post hpost).mono (fun _ h ↦ .inl h)
          fun _ h ↦ h.elim) (.inr ⟨he, hl⟩)

/-- **A call of `calloc`**: from `calloc`'s entry with the runtime's precondition, `calloc`
returns, the callee-saved registers and the direction flag kept, its effect a `Frame` from the
entry; RAX null with the live blocks unchanged, or a block of `RDI · RSI` zero bytes handed out and
live. -/
theorem calloc_call [Host] {S : Nat} (hca : CallocSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "calloc") (hpre : RtPre rt S σ st.data)
    (hdf : st.data.df = false) (hn : 0 < (reg st.data .rdi).toNat * (reg st.data .rsi).toNat)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      Saved st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (fun _ ↦ False) st.data st'.data →
      ((reg st'.data .rax = 0 ∧ σ'.live = σ.live) ∨ (reg st'.data .rax ≠ 0 ∧
        Handed S σ σ' (fun _ ↦ False) st.data st'.data (reg st'.data .rax)
          ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ∧
        BytesAt st'.data.dmem (reg st'.data .rax)
          (List.replicate ((reg st.data .rdi).toNat * (reg st.data .rsi).toNat) 0) ∧
        σ'.live = (reg st'.data .rax, (reg st.data .rdi).toNat * (reg st.data .rsi).toNat) ::
          σ.live)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  Eventually.bind (Spec.apply (hca σ) hpc ⟨hpre, hn, hdf⟩)
    fun st' ⟨h1, h2, ⟨σ', ⟨hpost, ha, _⟩, hz⟩, h4⟩ ↦ cont st' σ' h1 h2 hpost.1 h4
      (Frame.of_post hpost) (ha.imp id fun ⟨a, b, _, c⟩ ↦ ⟨a, b, (hz a).2, c⟩)

/-- **A call of `free` on a live block**: from `free`'s entry with the runtime's precondition and
the block live, `free` returns, the callee-saved registers and the direction flag kept, the block
no longer live, and its effect a `Frame` from the entry with the block given back. -/
theorem free_call [Host] {S n : Nat} (hfree : FreeSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "free") (hpre : RtPre rt S σ st.data)
    (hdf : st.data.df = false) (hlive : (reg st.data .rdi, n) ∈ σ.live)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      Saved st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (InRange (reg st.data .rdi) n) st.data st'.data →
      σ'.live = σ.live.erase (reg st.data .rdi, n) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hbm, hbw, hb0⟩ := hpre.2.2.1.2.2 _ hlive
  refine Eventually.bind (Spec.apply (hfree σ n) hpc ⟨⟨hpre, .inr ⟨hlive, hbm, hbw⟩⟩, hdf⟩)
    fun st' ⟨h1, h2, ⟨σ', hp⟩, h4⟩ ↦ ?_
  rcases hp with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd h0 hb0.1
  · exact cont st' σ' h1 h2 hpost.1 h4 (Frame.of_post hpost) hl

end

end ProverX64V3Clmul.KeccakGkr

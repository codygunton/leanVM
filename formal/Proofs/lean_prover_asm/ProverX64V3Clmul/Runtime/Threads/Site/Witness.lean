import ProverX64V3Clmul.Runtime.Threads.Site.MemCall

/-!
# `MemCalls` is no vacuous hypothesis (threads)

`libCalls_exist`: under `LibApart`, for any type of the library's state, a `LibCalls` exists that is `MemCallIn` at
`memcpy`, `memmove`, `memset` and `bcmp` (`MemCalls`) and `TlsCall` at `__tls_get_addr` (`TlsCalls`), and so meets
`LibCalls`'s own `frame` and `agree`: such a call changes only its footprint (`memCallIn_frame`), and from a memory
that agrees on its footprint it does the same. At `__tls_get_addr` it reads the `tls_index` (its premises) and its
return address, and may write the thread's `errno` word. Its library owns no byte and is always in order.

- `memCallIn_agree`: from a memory that agrees on `memRd` and `memWr`, every return is one from the old memory with
  the same registers, agreeing on them (`copy_end` for `memcpy`, `memmove` and `memset`; `bcmp` apart): the old
  memory with the call's writes merged in (`mergeOn`).
-/

namespace ProverAsm.Threads.Site

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-! ## Memory merged on listed bytes -/

/-- `a` with the bytes `l` as `b` has them. -/
def mergeOn (a b : DataMem) : List (BitVec 64) → DataMem
  | [] => a
  | x :: l => mergeOn (match b.get? x with | some v => a.insert x v | none => a.erase x) b l

theorem get?_mergeOn (b : DataMem) (q : BitVec 64) :
    ∀ (l : List (BitVec 64)) (a : DataMem), (mergeOn a b l).get? q = if q ∈ l then b.get? q else a.get? q
  | [], a => by simp [mergeOn]
  | x :: l, a => by
    rw [mergeOn, get?_mergeOn b q l]
    have hx : (match b.get? x with | some v => a.insert x v | none => a.erase x).get? q =
        if x = q then b.get? q else a.get? q := by
      split <;> rename_i h <;>
        simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_erase,
          beq_iff_eq] at h ⊢ <;> split <;> simp_all
    rw [hx]
    by_cases h1 : q ∈ l
    · simp [h1]
    · by_cases h2 : x = q
      · subst h2; simp [h1]
      · have h3 : q ≠ x := fun e ↦ h2 e.symm
        simp [h1, h2, h3]

/-- The `n` addresses from `a`. -/
def addrsOf (a : BitVec 64) (n : Nat) : List (BitVec 64) := (List.range n).map (a + BitVec.ofNat 64 ·)

theorem mem_addrsOf {a q : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) : q ∈ addrsOf a n ↔ InRange a n q := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    show (a + BitVec.ofNat 64 i - a).toNat < n
    rw [toNat_add_ofNat_sub _ (by omega)]
    exact hi'
  · intro h
    exact List.mem_map.mpr ⟨(q - a).toNat, List.mem_range.mpr h, by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) :=
  (mem_addrsOf hn).1 (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem mapped_tr {dm d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped dm a n)
    (he : ∀ i < n, dm.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : Mapped d a n :=
  fun i hi ↦ by rw [← he i hi]; exact h i hi

theorem bytesOf_tr {dm d : DataMem} {a : BitVec 64} {n : Nat}
    (he : ∀ i < n, dm.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d a n = NativeRustcX64.bytesOf dm a n :=
  List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

theorem getElem_eq_of {l l' : List UInt8} (h : l = l') {i : Nat} (hi : i < l.length) (hi' : i < l'.length) :
    l[i] = l'[i] := by subst h; rfl

theorem stack_n {m : MachineData} {S : Nat} (h : StackOk m S) : S + 8 ≤ 2 ^ 64 := by
  have := h.1; have := h.2.1; omega

theorem slot_in {m : MachineData} {S : Nat} (h : StackOk m S) {j : Nat} (hj : j < 8) :
    scratchRet m S (rspOf m + BitVec.ofNat 64 j) := by
  have h1 := h.1; have h2 := h.2.1
  unfold scratchRet InRange
  bv_omega

theorem stack_in {m : MachineData} {S : Nat} (h : StackOk m S) {i : Nat} (hi : i < S + 8) :
    scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) :=
  inRange_add hi (stack_n h)

theorem scratch_ret_w {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q := by
  unfold scratch scratchRet InRange at *; omega

/-! ## A call from a memory that agrees on its footprint -/

/-- The post of `memcpy`, `memmove` and `memset`: the bytes `bs` of the memory at the destination. -/
def CopyPost (bs : DataMem → List UInt8) (m m' : MachineData) : Prop :=
  reg m' .rax = reg m .rdi ∧ BytesAt m'.dmem (reg m .rdi) (bs m.dmem) ∧
    SameOutside m.dmem m'.dmem (InRange (reg m .rdi) (reg m .rdx).toNat) ∧ Saved m m'

/-- The old memory `m`, with what a return `st'` from the memory `d` wrote merged in. -/
def merged (m : MachineData) (S : Nat) (st' : MachineState) : MachineState :=
  ⟨{ st'.data with
    dmem := (mergeOn m.dmem st'.data.dmem
      (addrsOf (reg m .rdi) (reg m .rdx).toNat ++ addrsOf (rspOf m - BitVec.ofNat 64 S) S)) }, st'.pc⟩

open Classical in
/-- **A copy from a memory that agrees on its footprint**: a return from `d` is one from `m` with the call's writes
merged in, which agrees with it on them, and outside them is `m` where the return is `d`. -/
theorem copy_end {S : Nat} {m : MachineData} {d : DataMem} {st' : MachineState} {bs : DataMem → List UInt8}
    (hst : StackOk m S) (hnw : NoWrap (reg m .rdi) (reg m .rdx).toNat)
    (hagW : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratchRet m S q → m.dmem.get? q = d.get? q)
    (hbs : bs d = bs m.dmem) (hlen : (bs m.dmem).length = (reg m .rdx).toNat)
    (hr : RetOf (fun m m' ↦ UpToScratch S (CopyPost bs) m m' ∧ m'.df = false) { m with dmem := d } st') :
    RetOf (fun m m' ↦ UpToScratch S (CopyPost bs) m m' ∧ m'.df = false) m (merged m S st') ∧
      ∀ q, (InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q →
        (merged m S st').data.dmem.get? q = st'.data.dmem.get? q) ∧
      (¬ (InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q) →
        (merged m S st').data.dmem.get? q = m.dmem.get? q ∧ st'.data.dmem.get? q = d.get? q) := by
  obtain ⟨hpc', hrsp', ⟨⟨dv, hP, hso⟩, hk⟩, hdf'⟩ := hr
  have hn : (reg m .rdx).toNat ≤ 2 ^ 64 := by have := hnw; unfold NoWrap at this; omega
  have hS : S ≤ 2 ^ 64 := by have := stack_n hst; omega
  have hL : ∀ q, q ∈ addrsOf (reg m .rdi) (reg m .rdx).toNat ++ addrsOf (rspOf m - BitVec.ofNat 64 S) S ↔
      InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q := fun q ↦ by
    rw [List.mem_append, mem_addrsOf hn, mem_addrsOf hS]; rfl
  have hin : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q →
      (merged m S st').data.dmem.get? q = st'.data.dmem.get? q := fun q h ↦ by
    show (mergeOn _ _ _).get? q = _
    rw [get?_mergeOn, ite_eq_left ((hL q).2 h)]
  have hout : ∀ q, ¬ (InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q) →
      (merged m S st').data.dmem.get? q = m.dmem.get? q := fun q h ↦ by
    show (mergeOn _ _ _).get? q = _
    rw [get?_mergeOn, ite_eq_right (fun h' ↦ h ((hL q).1 h'))]
  have hd : ∀ q, q ∈ addrsOf (reg m .rdi) (reg m .rdx).toNat ↔ InRange (reg m .rdi) (reg m .rdx).toNat q :=
    fun q ↦ mem_addrsOf hn
  let dd := mergeOn m.dmem dv (addrsOf (reg m .rdi) (reg m .rdx).toNat)
  have hdd : ∀ q, dd.get? q = if InRange (reg m .rdi) (reg m .rdx).toNat q then dv.get? q else m.dmem.get? q :=
    fun q ↦ by
      show (mergeOn _ _ _).get? q = _
      rw [get?_mergeOn]
      by_cases h : InRange (reg m .rdi) (reg m .rdx).toNat q
      · rw [ite_eq_left ((hd q).2 h), ite_eq_left h]
      · rw [ite_eq_right (fun h' ↦ h ((hd q).1 h')), ite_eq_right h]
  have hret : retOf { m with dmem := d } = retOf m :=
    ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ (hagW _ (.inr (slot_in hst hj))).symm
  refine ⟨⟨hpc'.trans hret, hrsp', ⟨⟨dd, ⟨hP.1, fun i hi ↦ ?_, fun p hp ↦ ?_, hP.2.2.2.1, fun p hp ↦ ?_⟩,
    fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩, hdf'⟩, fun q ↦ ⟨hin q, fun h ↦ ⟨hout q h, ?_⟩⟩⟩
  · have hi' : i < (reg m .rdx).toNat := hlen ▸ hi
    have hb := hP.2.1 i (by rw [hbs]; exact hi)
    rw [hdd, ite_eq_left (inRange_add hi' hn), hb, getElem_eq_of hbs]
  · rw [hdd, ite_eq_right hp]
  · rw [hdd]
    split
    · rename_i h
      exact hP.2.2.2.2 p (by show (d.get? p).isSome; rw [← hagW p (.inl h)]; exact hp)
    · exact hp
  · by_cases h : InRange (reg m .rdi) (reg m .rdx).toNat p
    · rw [hin p (.inl h), hdd, ite_eq_left h]
      exact hso p hp
    · rw [hout p fun h' ↦ h'.elim h hp, hdd, ite_eq_right h]
  · by_cases h : InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p
    · rw [hin p h]
      exact hk p (by show (d.get? p).isSome; rw [← hagW p (h.imp id scratch_ret_w)]; exact hp)
    · rw [hout p h]; exact hp
  · have h1 : ¬ InRange (reg m .rdi) (reg m .rdx).toNat q := fun h' ↦ h (.inl h')
    have h2 : ¬ scratch m S q := fun h' ↦ h (.inr h')
    exact (hso q h2).trans (hP.2.2.1 q h1)

theorem stack_tr {m : MachineData} {S : Nat} {d : DataMem} (hst : StackOk m S)
    (hag : ∀ q, scratchRet m S q → m.dmem.get? q = d.get? q) : StackOk { m with dmem := d } S :=
  ⟨hst.1, hst.2.1, mapped_tr hst.2.2 fun _ hi ↦ hag _ (stack_in hst hi)⟩

section
variable [Kraken.Labels]

/-- **A call from a memory that agrees on its footprint**: every return is one from the old memory, with the same
registers and place, that agrees with it on the footprint. -/
theorem memCallIn_agree {rt : Runtime} {st : MachineState} {P : MachineState → Prop} {d : DataMem}
    (h : MemCallIn rt.loose (memRd rt.loose st) (memWr rt.loose st) st P)
    (hag : ∀ q, memRd rt.loose st q ∨ memWr rt.loose st q → st.data.dmem.get? q = d.get? q) :
    MemCallIn rt.loose (memRd rt.loose st) (memWr rt.loose st) (view st d) fun st' ↦ ∃ s₁, P s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, memRd rt.loose st q ∨ memWr rt.loose st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  rcases h with ⟨S, h0, hpc, hpre, hst, hdf, hrd, hwr, hpost⟩ | ⟨S, h0, hpc, hpre, hdf, hrd, hwr, hpost⟩ |
    ⟨S, h0, hpc, hpre, hst, hdf, hrd, hwr, hpost⟩ | ⟨S, h0, hpc, hpre, hdf, hrd, hwr, hpost⟩
  · obtain ⟨-, hmd, hms, hn1, hn2, ha1, ha2⟩ := hpre
    have hagW : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratchRet st.data S q →
        st.data.dmem.get? q = d.get? q :=
      fun q hq ↦ hag q (hq.elim (fun h ↦ .inr (hwr q (.inl h))) fun h ↦ .inl (hrd q (.inr h)))
    have hsrc : ∀ i < (reg st.data .rdx).toNat, st.data.dmem.get? (reg st.data .rsi + BitVec.ofNat 64 i) =
        d.get? (reg st.data .rsi + BitVec.ofNat 64 i) := fun i hi ↦
      hag _ (.inl (hrd _ (.inl (inRange_add hi (by have := hn2; unfold NoWrap at this; omega)))))
    have hst0 := stack_tr hst fun q hq ↦ hagW q (.inr hq)
    refine .inl ⟨S, h0, hpc, ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst0 (Nat.zero_le _),
      mapped_tr hmd fun i hi ↦ hagW _ (.inl (inRange_add hi (by have := hn1; unfold NoWrap at this; omega))),
      mapped_tr hms hsrc, hn1, hn2, ha1, ha2⟩, hst0, .loose hdf.1, hrd, hwr, fun st' hr ↦ ?_⟩
    obtain ⟨h1, h2⟩ := copy_end (bs := fun dm ↦ NativeRustcX64.bytesOf dm (reg st.data .rsi) (reg st.data .rdx).toNat)
      hst hn1 hagW (bytesOf_tr hsrc) (by simp [NativeRustcX64.bytesOf]) hr
    refine ⟨_, hpost _ h1, rfl, rfl, fun q hq ↦ ?_⟩
    by_cases hc : InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data S q
    · exact (h2 q).1 hc
    · rw [((h2 q).2 hc).1, ((h2 q).2 hc).2]; exact hag q hq
  · obtain ⟨hst, hmd, hms, hn1, hn2, ha⟩ := hpre
    have hagW : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratchRet st.data S q →
        st.data.dmem.get? q = d.get? q :=
      fun q hq ↦ hag q (hq.elim (fun h ↦ .inr (hwr q (.inl h))) fun h ↦ .inl (hrd q (.inr h)))
    have hsrc : ∀ i < (reg st.data .rdx).toNat, st.data.dmem.get? (reg st.data .rsi + BitVec.ofNat 64 i) =
        d.get? (reg st.data .rsi + BitVec.ofNat 64 i) := fun i hi ↦
      hag _ (.inl (hrd _ (.inl (inRange_add hi (by have := hn2; unfold NoWrap at this; omega)))))
    have hst0 := stack_tr hst fun q hq ↦ hagW q (.inr hq)
    refine .inr (.inl ⟨S, h0, hpc, ⟨hst0,
      mapped_tr hmd fun i hi ↦ hagW _ (.inl (inRange_add hi (by have := hn1; unfold NoWrap at this; omega))),
      mapped_tr hms hsrc, hn1, hn2, ha⟩, .loose hdf.1, hrd, hwr, fun st' hr ↦ ?_⟩)
    obtain ⟨h1, h2⟩ := copy_end (bs := fun dm ↦ NativeRustcX64.bytesOf dm (reg st.data .rsi) (reg st.data .rdx).toNat)
      hst hn1 hagW (bytesOf_tr hsrc) (by simp [NativeRustcX64.bytesOf]) hr
    refine ⟨_, hpost _ h1, rfl, rfl, fun q hq ↦ ?_⟩
    by_cases hc : InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data S q
    · exact (h2 q).1 hc
    · rw [((h2 q).2 hc).1, ((h2 q).2 hc).2]; exact hag q hq
  · obtain ⟨-, hmd, hn1, ha⟩ := hpre
    have hagW : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratchRet st.data S q →
        st.data.dmem.get? q = d.get? q :=
      fun q hq ↦ hag q (hq.elim (fun h ↦ .inr (hwr q (.inl h))) fun h ↦ .inl (hrd q h))
    have hst0 := stack_tr hst fun q hq ↦ hagW q (.inr hq)
    refine .inr (.inr (.inl ⟨S, h0, hpc, ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst0 (Nat.zero_le _),
      mapped_tr hmd fun i hi ↦ hagW _ (.inl (inRange_add hi (by have := hn1; unfold NoWrap at this; omega))),
      hn1, ha⟩, hst0, .loose hdf.1, hrd, hwr, fun st' hr ↦ ?_⟩))
    obtain ⟨h1, h2⟩ := copy_end (bs := fun _ ↦ List.replicate (reg st.data .rdx).toNat (UInt8.ofNat (reg st.data .rsi).toNat))
      hst hn1 hagW rfl (by simp) hr
    refine ⟨_, hpost _ h1, rfl, rfl, fun q hq ↦ ?_⟩
    by_cases hc : InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data S q
    · exact (h2 q).1 hc
    · rw [((h2 q).2 hc).1, ((h2 q).2 hc).2]; exact hag q hq
  · obtain ⟨hst, hma, hmb, hna, hnb⟩ := hpre
    have hS : S ≤ 2 ^ 64 := by have := stack_n hst; omega
    have hagS : ∀ q, scratchRet st.data S q → st.data.dmem.get? q = d.get? q :=
      fun q hq ↦ hag q (.inl (hrd q (.inr (.inr hq))))
    have hsa : ∀ i < (reg st.data .rdx).toNat, st.data.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 i) =
        d.get? (reg st.data .rdi + BitVec.ofNat 64 i) := fun i hi ↦
      hag _ (.inl (hrd _ (.inl (inRange_add hi (by have := hna; unfold NoWrap at this; omega)))))
    have hsb : ∀ i < (reg st.data .rdx).toNat, st.data.dmem.get? (reg st.data .rsi + BitVec.ofNat 64 i) =
        d.get? (reg st.data .rsi + BitVec.ofNat 64 i) := fun i hi ↦
      hag _ (.inl (hrd _ (.inr (.inl (inRange_add hi (by have := hnb; unfold NoWrap at this; omega))))))
    have hst0 := stack_tr hst hagS
    refine .inr (.inr (.inr ⟨S, h0, hpc, ⟨hst0, mapped_tr hma hsa, mapped_tr hmb hsb, hna, hnb⟩, hdf, hrd, hwr,
      fun st' hr ↦ ?_⟩))
    obtain ⟨hpc', hrsp', ⟨hiff, hso, hregs, hk⟩, hdf'⟩ := hr
    let s₁ : MachineState :=
      ⟨{ st'.data with dmem := mergeOn st.data.dmem st'.data.dmem (addrsOf (rspOf st.data - BitVec.ofNat 64 S) S) },
        st'.pc⟩
    have hL : ∀ q, q ∈ addrsOf (rspOf st.data - BitVec.ofNat 64 S) S ↔ scratch st.data S q := fun q ↦ mem_addrsOf hS
    have hin : ∀ q, scratch st.data S q → s₁.data.dmem.get? q = st'.data.dmem.get? q := fun q h ↦ by
      show (mergeOn _ _ _).get? q = _
      rw [get?_mergeOn, ite_eq_left ((hL q).2 h)]
    have hout : ∀ q, ¬ scratch st.data S q → s₁.data.dmem.get? q = st.data.dmem.get? q := fun q h ↦ by
      show (mergeOn _ _ _).get? q = _
      rw [get?_mergeOn, ite_eq_right (fun h' ↦ h ((hL q).1 h'))]
    have hret : retOf { st.data with dmem := d } = retOf st.data :=
      ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ (hagS _ (slot_in hst hj)).symm
    refine ⟨s₁, hpost s₁ ⟨hpc'.trans hret, hrsp', ⟨?_, fun q hq ↦ hout q hq, hregs, fun p hp ↦ ?_⟩, hdf'⟩, rfl, rfl,
      fun q hq ↦ ?_⟩
    · have hiff' : (reg st'.data .rax).setWidth 32 = 0 ↔
          NativeRustcX64.bytesOf d (reg st.data .rdi) (reg st.data .rdx).toNat =
            NativeRustcX64.bytesOf d (reg st.data .rsi) (reg st.data .rdx).toNat := hiff
      rw [bytesOf_tr hsa, bytesOf_tr hsb] at hiff'
      exact hiff'
    · by_cases h : scratch st.data S p
      · rw [hin p h]; exact hk p (by show (d.get? p).isSome; rw [← hagS p (scratch_ret_w h)]; exact hp)
      · rw [hout p h]; exact hp
    · by_cases hc : scratch st.data S q
      · exact hin q hc
      · rw [hout q hc, hso q hc]; exact hag q hq

end

/-! ## Memory merged on a set -/

open Classical in
/-- Some memory holds the bytes of `F` as `b` does and the others as `a` does: `a` merged with `b` on every address
that `F` holds. -/
theorem mergeIf_exists (a b : DataMem) (F : BitVec 64 → Prop) :
    ∃ c : DataMem, ∀ q, c.get? q = if F q then b.get? q else a.get? q := by
  refine ⟨mergeOn a b (((List.range (2 ^ 64)).map (BitVec.ofNat 64)).filter fun q ↦ decide (F q)), fun q ↦ ?_⟩
  have hm : q ∈ ((List.range (2 ^ 64)).map (BitVec.ofNat 64)).filter (fun q ↦ decide (F q)) ↔ F q := by
    rw [List.mem_filter]
    exact ⟨fun h ↦ of_decide_eq_true h.2, fun h ↦ ⟨mem_allAddrs q, decide_eq_true h⟩⟩
  rw [get?_mergeOn]
  by_cases h : F q
  · rw [ite_eq_left (hm.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hm.1 h')), ite_eq_right h]

/-- `a` with the bytes of `F` as `b` has them. A choice, so that no reduction unfolds it to the list of every
address. -/
noncomputable def mergeIf (a b : DataMem) (F : BitVec 64 → Prop) : DataMem := (mergeIf_exists a b F).choose

theorem mergeIf_in {a b : DataMem} {F : BitVec 64 → Prop} {q : BitVec 64} (h : F q) :
    (mergeIf a b F).get? q = b.get? q := by
  rw [mergeIf, (mergeIf_exists a b F).choose_spec q, ite_eq_left h]

theorem mergeIf_out {a b : DataMem} {F : BitVec 64 → Prop} {q : BitVec 64} (h : ¬ F q) :
    (mergeIf a b F).get? q = a.get? q := by
  rw [mergeIf, (mergeIf_exists a b F).choose_spec q, ite_eq_right h]

/-! ## The witness -/

open Classical in
/-- The library's calls, its bytes `own`, always in order, a thread's `errno` word `off` from its block:
`MemCallIn` at the memory functions, `TlsCall` elsewhere. -/
noncomputable def wCall [Kraken.Labels] (rt : Runtime) (off : BitVec 64) (own : BitVec 64 → Prop) (tb : BitVec 64)
    (st : MachineState) (P : MachineState → Prop) : Prop :=
  if MemPc st.pc then MemCallIn rt.loose (memRd rt.loose st) (memWr rt.loose st) st P else TlsCall rt True own off tb st P

open Classical in
/-- Their reads: `memRd`, or `__tls_get_addr`'s (`libRd`, the `tls_index` named). -/
noncomputable def wRd [Kraken.Labels] (rt : Runtime) (st : MachineState) (q : BitVec 64) : Prop :=
  if MemPc st.pc then memRd rt.loose st q else libRd rt (fun m ↦ InRange (reg m .rdi) 16) st.data q

open Classical in
/-- Their writes: `memWr`, or `__tls_get_addr`'s (`libWr` with the thread's `errno` word). -/
noncomputable def wWr [Kraken.Labels] (rt : Runtime) (off tb : BitVec 64) (st : MachineState) (q : BitVec 64) :
    Prop :=
  if MemPc st.pc then memWr rt.loose st q else libWr rt (fun _ ↦ InRange (tb + off) 4) st.data q

section
variable [Kraken.Labels]

theorem w_frame (rt : Runtime) (off : BitVec 64) (own : BitVec 64 → Prop) (tb : BitVec 64) (st : MachineState)
    (P : MachineState → Prop) (h : wCall rt off own tb st P) :
    wCall rt off own tb st fun st' ↦ P st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ wWr rt off tb st q ∨ own q) := by
  by_cases hm : MemPc st.pc
  · simp only [wCall, wWr, hm, ite_true] at h ⊢
    exact memCallIn_mono (fun _ hs ↦ ⟨hs.1, fun q hq ↦ hs.2 q fun hw ↦ hq (.inl hw)⟩) (memCallIn_frame h)
  · simp only [wCall, wWr, hm, ite_false] at h ⊢
    exact ⟨h.1, h.2.1, fun st' hr ↦ ⟨h.2.2 st' hr, fun q hq ↦ hr.2.2.2.1 q hq⟩⟩

omit [Kraken.Labels] in
/-- The return address's bytes are of the call's stack, at any budget. -/
theorem slot_any {m : MachineData} {S j : Nat} (hj : j < 8) : scratchRet m S (rspOf m + BitVec.ofNat 64 j) := by
  unfold scratchRet InRange
  have e : rspOf m + BitVec.ofNat 64 j - (rspOf m - BitVec.ofNat 64 S) = BitVec.ofNat 64 S + BitVec.ofNat 64 j := by
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 := Nat.mod_le (S % 2 ^ 64 + j % 2 ^ 64) (2 ^ 64)
  have h2 := Nat.mod_le S (2 ^ 64)
  have h3 := Nat.mod_le j (2 ^ 64)
  omega

theorem w_agree (rt : Runtime) (off : BitVec 64) (own : BitVec 64 → Prop) (tb : BitVec 64) (st : MachineState)
    (P : MachineState → Prop) (d : DataMem) (h : wCall rt off own tb st P)
    (hag : ∀ q, wRd rt st q ∨ wWr rt off tb st q → st.data.dmem.get? q = d.get? q) :
    wCall rt off own tb ⟨{ st.data with dmem := d }, st.pc⟩ fun st' ↦ ∃ s₁, P s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, wRd rt st q ∨ wWr rt off tb st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  by_cases hm : MemPc st.pc
  · simp only [wCall, wRd, wWr, hm, ite_true] at h hag ⊢
    exact memCallIn_agree (st := st) h hag
  · simp only [wCall, wRd, wWr, hm, ite_false] at h hag ⊢
    have hslot : ∀ j < 8, st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 j) =
        d.get? (rspOf st.data + BitVec.ofNat 64 j) := fun j hj ↦ hag _ (.inl (.inl (slot_any hj)))
    have hidx : ∀ j < 8, st.data.dmem.get? (reg st.data .rdi + 8#64 + BitVec.ofNat 64 j) =
        d.get? (reg st.data .rdi + 8#64 + BitVec.ofNat 64 j) := fun j hj ↦ hag _ (.inl (.inr (by
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) by
            apply BitVec.eq_of_toNat_eq; simp]
          exact inRange_add (by omega) (by decide))))
    -- the premises hold of the agreeing memory: the stack and the `tls_index` agree
    obtain ⟨hok, hst, hdf, hal, hno, hmi, hnw⟩ := h.2.1
    have hpre : TlsPre rt True own { st.data with dmem := d } :=
      ⟨hok, stack_tr hst fun q hq ↦ hag q (.inl (.inl hq)), hdf, hal, hno,
        mapped_tr hmi fun j hj ↦ hag _ (.inl (.inr (inRange_add hj (by decide)))), hnw⟩
    -- the library's bytes come from the call's end, but those unmapped in the hole, which stay so
    let X : BitVec 64 → Prop := fun q ↦ libWr rt (fun _ ↦ InRange (tb + off) 4) st.data q ∨
      (own q ∧ ¬ (InHole q ∧ (st.data.dmem.get? q).isNone))
    refine ⟨h.1, hpre, fun st' hr ↦ ⟨⟨{ st'.data with dmem := mergeIf st.data.dmem st'.data.dmem X }, st'.pc⟩,
      h.2.2 _ ⟨?_, hr.2.1, ?_, fun q hq ↦ ?_, ⟨hr.2.2.2.2.1.1, fun q hq hs ↦ ?_⟩, fun q hq hn ↦ ?_,
        hr.2.2.2.2.2.2⟩, rfl, rfl, fun q hq ↦ ?_⟩⟩
    · exact hr.1.trans (ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ (hslot j hj).symm)
    · show reg st'.data .rax = _
      rw [hr.2.2.1, wordOf_congr (d' := st.data.dmem) fun i hi ↦ (hidx i hi).symm]
    · exact mergeIf_out fun hx ↦ hq (hx.imp id (·.1))
    · by_cases hx : X q
      · show ((mergeIf _ _ X).get? q).isSome
        rw [mergeIf_in hx]
        rcases hx with hs' | ⟨ho, -⟩
        · exact hr.2.2.2.2.1.2 q hq (by rw [← hag q (.inr hs')]; exact hs)
        · exact absurd ho hq
      · show ((mergeIf _ _ X).get? q).isSome
        rw [mergeIf_out hx]
        exact hs
    · show ((mergeIf _ _ X).get? q).isNone
      by_cases hx : X q
      · rw [mergeIf_in hx]
        rcases hx with hs' | ⟨-, hnh⟩
        · exact hr.2.2.2.2.2.1 q hq (by rw [← hag q (.inr hs')]; exact hn)
        · exact absurd ⟨hq, hn⟩ hnh
      · rw [mergeIf_out hx]
        exact hn
    · by_cases hx : X q
      · exact mergeIf_in hx
      · rw [mergeIf_out hx, hag q hq]
        by_cases hY : libWr rt (fun _ ↦ InRange (tb + off) 4) st.data q ∨ own q
        · rcases hY with hs' | ho
          · exact absurd (.inl hs') hx
          · have hh : InHole q ∧ (st.data.dmem.get? q).isNone :=
              Classical.byContradiction fun hh ↦ hx (.inr ⟨ho, hh⟩)
            have hd : (d.get? q).isNone := by rw [← hag q hq]; exact hh.2
            have h' := hr.2.2.2.2.2.1 q hh.1 hd
            rw [Option.isNone_iff_eq_none] at h' hd
            rw [hd, h']
        · exact (hr.2.2.2.1 q hY).symm

theorem w_mono (rt : Runtime) (off : BitVec 64) (own : BitVec 64 → Prop) (tb : BitVec 64) (st : MachineState)
    {P Q : MachineState → Prop} (hPQ : ∀ s, P s → Q s) (h : wCall rt off own tb st P) : wCall rt off own tb st Q := by
  by_cases hm : MemPc st.pc
  · simp only [wCall, hm, ite_true] at h ⊢
    exact memCallIn_mono hPQ h
  · simp only [wCall, hm, ite_false] at h ⊢
    exact ⟨h.1, h.2.1, fun st' hr ↦ hPQ _ (h.2.2 st' hr)⟩

/-- **The library's calls exist**: under `LibApart`, for any type `G` of the library's state and any distance `off`
of a thread's `errno` word from its block, some `LibCalls G` is `MemCallIn` at the memory functions (`MemCalls`) and
`TlsCall` at `__tls_get_addr` (`TlsCalls`). -/
theorem libCalls_exist (hA : LibApart) (rt : Runtime) (off : BitVec 64) (G : Type) :
    ∃ C : LibCalls G, MemCalls rt.loose C ∧ TlsCalls rt C off := by
  have htls : ∀ (st : MachineState), st.pc = Kraken.label! "__tls_get_addr@PLT" → ¬ MemPc st.pc :=
    fun st h hm ↦ hA.ne.2.2.2.2.2.2 _ hm h
  refine ⟨⟨fun tb g st P ↦ wCall rt off (fun _ ↦ False) tb st (P g), fun _ _ ↦ wRd rt,
    fun tb _ ↦ wWr rt off tb, fun _ _ ↦ False, fun _ ↦ True,
    fun tb _ st _ h ↦ w_mono rt off _ tb st (fun _ hs ↦ ⟨hs, fun _ ↦ trivial⟩) h,
    fun tb g st _ _ hPQ h ↦ w_mono rt off _ tb st (hPQ g) h,
    fun tb _ st _ h ↦ w_mono rt off _ tb st (fun _ hs ↦ ⟨hs.1, fun q hq ↦ hs.2 q fun h ↦
      hq (h.elim .inl False.elim)⟩) (w_frame rt off _ tb st _ h),
    fun tb g st P d h hag ↦ w_agree rt off _ tb st (P g) d h hag, fun _ _ _ ↦ true⟩,
    fun tb g st hm ↦ ⟨?_, ?_, fun P ↦ ?_, rfl⟩, fun tb g st h ↦ ⟨?_, ?_, fun P ↦ ?_⟩⟩
  · funext q; simp only [wRd, hm, ite_true]
  · funext q; simp only [wWr, hm, ite_true]
  · simp only [wCall, hm, ite_true]
  · funext q; simp only [wRd, htls st h, ite_false]
  · funext q; simp only [wWr, htls st h, ite_false]
  · simp only [wCall, htls st h, ite_false]

end

end ProverAsm.Threads.Site

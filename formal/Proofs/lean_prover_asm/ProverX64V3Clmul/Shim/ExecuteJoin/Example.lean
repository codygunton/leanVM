import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverAsm.Witness.ColdRandom
import ProverX64V3Clmul.Runtime.HostSame
import ProverAsm.Witness.FaultInput
import ProverAsm.Witness.ModelLibrary
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# A proper call of `leanvm_prover_execute`, on one host (x86-64)

**`proper_call`**: the premises of `ExecuteCorrect` hold together, with no premise, on `hostE`, a host with a C library beside the program (`Witness/ModelLibrary.lean`), at the first call of a process, for an input on which the executor halts. **`legal_call`**: so there is a legal call (`Call.Legal`), and the theorems
of the join are not empty.

**`proper_again`**: if a proper call returns, the same call is proper again in the memory that it left, and `between_refl` the caller may do nothing between the two. So what the text says of a later call is not empty either.

**It is a consistency example on a model library**, as `Witness/ColdCall.lean`: no real process, one input of one instruction, an empty output buffer, and no pool. The execution is some one that exists (`trace_exists`). That it returns, or which end it has,
is not said.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Hrk (CallSpec HrkCallsOn)
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverAsm.Witness.FirstCall (mX stackX startX)
open ProverX64V3Clmul.DispKit (BackFrom CallOff LibDf Trace trace_exists)

private theorem apartOf {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k) (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k :=
  ProverAsm.Runtime.Fragment.apart_of_disjoint hn hk ha hb h

section
variable [Host] {p : Thread} {σ σ' : RtState} {K K' : BitVec 64 → Prop} {m : MachineData} {a : Args} {r : Nat → MachineState} {j : Nat}

/-- **After a return the caller may do nothing at all.** -/
theorem between_refl (h : Closed.Returned p K σ a m K' σ' r j) : Between p K' σ' (r j).data σ' (r j).data :=
  ⟨⟨⟨rfl, rfl⟩, h.library.2.1, fun _ _ ↦ rfl, h.apart, fun _ hc _ ↦ hc, fun _ hc ↦ .inl hc⟩, h.hole, h.library⟩

/-- The caller's registers at the same call once more: those of the first call, in the memory that it left. -/
def again (m : MachineData) (st : MachineState) : MachineData := { m with dmem := st.data.dmem }

/-- **After a return the same call is proper again**, on the input's bytes that are data memory. So the theorem's part on a later call is not empty, if a call returns. -/
theorem proper_again (C : Proper p K σ a m) (h : Closed.Returned p K σ a m K' σ' r j) : Proper p K' σ' { a with R := InMem a.R m.dmem } (again m (r j)) := by
  have off : ∀ {q}, CallByte a.n 8 a.R a.buf a.cap m q → (m.dmem.get? q).isSome → ¬ (σ.own q ∨ K q ∨ (m.dmem.get? q).isNone) := fun hq hs hx ↦ by
    have hc := C.own _ hq
    rcases hx with hx | hx | hx
    · exact hc.1 hx
    · exact hc.2 hx
    · exact ProverAsm.Runtime.not_none_of_some hs hx
  have stay : ∀ {q}, CallByte a.n 8 a.R a.buf a.cap m q → (m.dmem.get? q).isSome → ((r j).data.dmem.get? q).isSome := fun hq hs ↦ h.mapped _ hs (C.own _ hq).1 (C.own _ hq).2
  have same : ∀ {q}, CallByte a.n 8 a.R a.buf a.cap m q → (m.dmem.get? q).isSome → ¬ OutRegion (reg m .rsi) a.buf a.cap 8 q → ¬ InRange (rspOf m - BitVec.ofNat 64 a.n) a.n q → (r j).data.dmem.get? q = m.dmem.get? q := fun hq hs h1 h2 ↦
    h.memory _ fun hx ↦ by
      have ho := off hq hs
      rcases hx with hx | hx | hx | hx | hx
      · exact h1 hx
      · exact h2 hx
      · exact ho (.inl hx)
      · exact ho (.inr (.inl hx))
      · exact ho (.inr (.inr hx))
  have stk : ∀ {q}, InRange (rspOf m - BitVec.ofNat 64 a.n) a.n q → scratchRet m a.n q := fun hq ↦ inRange_le hq (Nat.le_add_right _ _)
  have struct : ∀ {q}, InRange (reg m .rsi + BitVec.ofNat 64 16) 16 q → InRange (reg m .rsi) 32 q := fun hq ↦ by
    have := C.wrap
    unfold NoWrap at this
    unfold InRange at hq ⊢
    bv_omega
  have inp : ∀ q, InMem a.R m.dmem q → (r j).data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    same (.inl hq.1) hq.2 (fun hx ↦ hx.elim (fun hx ↦ (C.apart.1 q hq.1).1 (struct hx)) (C.apart.1 q hq.1).2.1) fun hx ↦ (C.apart.1 q hq.1).2.2 (stk hx)
  have ret : ∀ i < 8, (r j).data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h1 := C.stack.1
    have h2 := C.stack.2.1
    have e : rspOf m + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 a.n + BitVec.ofNat 64 (a.n + i) := by bv_omega
    have hx : scratchRet m a.n (rspOf m + BitVec.ofNat 64 i) := e ▸ inRange_add (by omega)
    refine same (.inr (.inr (.inr hx))) (BarFix.mapped C.stack.2.2 hx) (fun h ↦ h.elim (fun h ↦ (C.apart.2.1 _ (struct h)).2 hx) fun h ↦ C.apart.2.2 _ h hx) fun h ↦ ?_
    unfold InRange at h
    bv_omega
  have hret : retOf (again m (r j)) = retOf m := by
    unfold retOf
    exact congrArg (fun x ↦ Int64.ofBitVec (BitVec.ofInt 64 (Option.getD x 0))) (loadInt_congr ret)
  exact {
    valid := C.valid
    hints := C.hints
    input := InputAt.congr (inputAt_mapped C.input) inp
    output := by
      obtain ⟨h1, h2, hw, hm, hb⟩ := C.output
      have hw32 : ∀ i < 32, InRange (reg m .rsi) 32 (reg m .rsi + BitVec.ofNat 64 i) := fun i hi ↦ inRange_add hi
      refine ⟨h1, h2, ⟨hw.1, fun i hi ↦ ⟨(hw.2 i hi).1, fun t ht ↦ ?_, (hw.2 i hi).2.2⟩⟩, fun i hi ↦ ?_, fun hc ↦ ?_⟩
      · have hi2 : i < 2 := by simpa using hi
        have hj8 : t < 8 := by simpa [leBytes] using ht
        have hb := (hw.2 i hi).2.1 t ht
        have e : at' (reg m .rsi) (8 * i) + BitVec.ofNat 64 t = reg m .rsi + BitVec.ofNat 64 (8 * i + t) := ProverAsm.Model.End.Repr.addr_add ..
        have hr := hw32 (8 * i + t) (by omega)
        refine Eq.trans ?_ hb
        show (r j).data.dmem.get? (at' (reg m .rsi) (8 * i) + BitVec.ofNat 64 t) = m.dmem.get? (at' (reg m .rsi) (8 * i) + BitVec.ofNat 64 t)
        refine same (.inr (.inl (e ▸ hr))) (by rw [hb]; rfl) (fun hx ↦ hx.elim (fun hx ↦ ?_) ((C.apart.2.1 _ (e ▸ hr)).1)) fun hx ↦ (C.apart.2.1 _ (e ▸ hr)).2 (stk hx)
        rw [e] at hx
        have hx : InRange (reg m .rsi + BitVec.ofNat 64 16) 16 (reg m .rsi + BitVec.ofNat 64 (8 * i + t)) := hx
        unfold InRange at hx
        have : 8 * i + t < 16 := by omega
        bv_omega
      · have e : at' (reg m .rsi) 16 + BitVec.ofNat 64 i = reg m .rsi + BitVec.ofNat 64 (16 + i) := ProverAsm.Model.End.Repr.addr_add ..
        have hr := hw32 (16 + i) (by omega)
        rw [← e] at hr
        exact stay (.inr (.inl hr)) (hm i hi)
      · obtain ⟨b1, b2, b3, b4⟩ := hb hc
        exact ⟨b1, b2, fun i hi ↦ stay (.inr (.inr (.inl (inRange_add hi)))) (b3 i hi), b4⟩
    width := C.width
    wrap := C.wrap
    align := C.align
    flag := C.flag
    outside := fun f hf k hk i hi ↦ by rw [hret]; exact C.outside f hf k hk i hi
    thread := C.thread
    back := by rw [hret]; exact C.back
    stack := ⟨C.stack.1, C.stack.2.1, fun i hi ↦ stay (.inr (.inr (.inr (inRange_add hi)))) (C.stack.2.2 i hi)⟩
    room := C.room
    apart := ⟨fun q hq ↦ C.apart.1 q hq.1, C.apart.2⟩
    own := fun q hq ↦ by
      have hc : CallByte a.n 8 a.R a.buf a.cap m q := hq.imp_left And.left
      have hs : (m.dmem.get? q).isSome := by
        rcases hq with hq | hq | hq | hq
        · exact hq.2
        · obtain ⟨i, hi, rfl⟩ := range_offset hq
          obtain ⟨-, -, hw, hm, -⟩ := C.output
          by_cases h16 : i < 16
          · have hi2 : i / 8 < 2 := by omega
            have hb := (hw.2 (i / 8) (by simpa using hi2)).2.1 (i % 8) (by simpa [leBytes] using Nat.mod_lt i (by decide))
            have e : at' (reg m .rsi) (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) = reg m .rsi + BitVec.ofNat 64 (8 * (i / 8) + i % 8) := ProverAsm.Model.End.Repr.addr_add ..
            rw [e, Nat.div_add_mod] at hb
            exact Option.isSome_iff_exists.2 ⟨_, hb⟩
          · have hb := hm (i - 16) (by omega)
            have e : at' (reg m .rsi) 16 + BitVec.ofNat 64 (i - 16) = reg m .rsi + BitVec.ofNat 64 (16 + (i - 16)) := ProverAsm.Model.End.Repr.addr_add ..
            rwa [e, Nat.add_sub_of_le (by omega)] at hb
        · have h0 : a.cap ≠ 0 := by
            rintro h0
            have hq : InRange a.buf (8 * a.cap) q := hq
            rw [h0] at hq
            exact Nat.not_lt_zero _ hq
          exact BarFix.mapped (C.output.2.2.2.2 h0).2.2.1 hq
        · exact BarFix.mapped C.stack.2.2 hq
      exact ⟨fun hx ↦ off hc hs (h.own q hx), fun hx ↦ off hc hs (or_left_comm.1 (h.kept q hx))⟩
    heap := fun b hb ↦ by
      rcases h.blocks b hb with hl | hn
      · exact C.heap b hl
      · have hw := h.library.2.1.2.2 b hb
        refine ProverX64V3Clmul.Shim.ExecuteJoin.apartOf hw.2.1 ?_ hw.2.2.2.2.1 (Nat.succ_pos _) fun q hq hx ↦ off (.inr (.inr (.inr hx))) (BarFix.mapped C.stack.2.2 hx) (hn q hq)
        have h1 := C.stack.1
        have h2 := C.stack.2.1
        show (rspOf m - BitVec.ofNat 64 a.n).toNat + (a.n + 8) ≤ 2 ^ 64
        rw [ProverAsm.Runtime.Fragment.sub_toNat h1]
        omega }

end

/-! ## The caller's own step -/

/-- No return address of code. -/
def noCode : Int64 := Int64.ofBitVec (BitVec.allOnes 64)

/-- What the caller writes into the memory `d` before its call: `n` and `0` into the two words that the result goes to, bytes `0xFF` at the return address and in the 8 bytes above it, and the word `w` into the last 8 bytes of the stack's memory. -/
def wrote (d : DataMem) (n : Nat) (w : BitVec 64) : DataMem :=
  writeBytes (writeBytes (writeBytes d 0x40000FF8#64 (fun i ↦ UInt8.ofNat (w.toNat / 256 ^ i)) 8) 0x28000310#64 (fun i ↦ if i < 8 then UInt8.ofNat (n / 256 ^ i) else 0) 16) 0x40000008#64 (fun _ ↦ 0xFF) 16

theorem wrote_get (d : DataMem) (n : Nat) (w : BitVec 64) (q : BitVec 64) : (wrote d n w).get? q =
    if (q - 0x40000008#64).toNat < 16 then some 0xFF else if (q - 0x28000310#64).toNat < 16 then some (if (q - 0x28000310#64).toNat < 8 then UInt8.ofNat (n / 256 ^ (q - 0x28000310#64).toNat) else 0) else
      if (q - 0x40000FF8#64).toNat < 8 then some (UInt8.ofNat (w.toNat / 256 ^ (q - 0x40000FF8#64).toNat)) else d.get? q := by
  unfold wrote
  rw [get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide)]

/-- The changed bytes. -/
def Written (q : BitVec 64) : Prop := 0x28000310 ≤ q.toNat ∧ q.toNat < 0x28000320 ∨ 0x40000008 ≤ q.toNat ∧ q.toNat < 0x40000018 ∨ 0x40000FF8 ≤ q.toNat ∧ q.toNat < 0x40001000

theorem wrote_same {d : DataMem} {n : Nat} {w : BitVec 64} {q : BitVec 64} (h : ¬ Written q) : (wrote d n w).get? q = d.get? q := by
  unfold Written at h
  rw [wrote_get, ite_eq_right (by bv_omega), ite_eq_right (by bv_omega), ite_eq_right (by bv_omega)]

theorem wrote_some [Host] {G C : Label → Nat} {n : Nat} {w : BitVec 64} (q : BitVec 64) : ((wrote (FirstCall.dX G C) n w).get? q).isSome = ((FirstCall.dX G C).get? q).isSome := by
  by_cases h : Written q
  · have hd : ((FirstCall.dX G C).get? q).isSome := by
      unfold Written at h
      rw [FirstCall.dX_get, ite_eq_left (by omega)]
      rfl
    rw [hd, wrote_get]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact hd
  · rw [wrote_same h]

theorem wrote_ret (d : DataMem) (n : Nat) (w : BitVec 64) {k : Nat} (hk : k + 8 ≤ 16) : ProverAsm.Runtime.WordAt (wrote d n w) (0x40000008#64 + BitVec.ofNat 64 k) 8 (BitVec.allOnes 64).toNat := by
  refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  have hb : ∀ i < 8, some (0xFF : UInt8) = some (UInt8.ofNat ((BitVec.allOnes 64).toNat / 256 ^ i)) := by decide
  rw [wrote_get, ite_eq_left (by bv_omega)]
  exact hb i hi

theorem wrote_word (d : DataMem) (n : Nat) (w : BitVec 64) : ProverAsm.Runtime.WordAt (wrote d n w) 0x40000FF8#64 8 w.toNat := by
  refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  have e : (0x40000FF8#64 + BitVec.ofNat 64 i - 0x40000FF8#64).toNat = i := by bv_omega
  rw [wrote_get, ite_eq_right (by bv_omega), ite_eq_right (by bv_omega), ite_eq_left (by omega), e]

theorem wrote_out (d : DataMem) {n : Nat} (w : BitVec 64) (hn : n < 2 ^ 64) : OutputWritten (wrote d n w) 0x28000300#64 n 0 := by
  have e : ∀ {k : Nat}, k < 16 → 0x28000310#64 + BitVec.ofNat 64 k - 0x28000310#64 = BitVec.ofNat 64 k := fun _ ↦ by bv_omega
  have low : ∀ {k : Nat}, k < 16 → (wrote d n w).get? (0x28000310#64 + BitVec.ofNat 64 k) = some (if k < 8 then UInt8.ofNat (n / 256 ^ k) else 0) := fun {k} hk ↦ by
    have hk2 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    rw [wrote_get, ite_eq_right (by bv_omega), e hk, hk2, ite_eq_left hk]
  have h8 : ∀ {v i : Nat}, i < (leBytes 8 v).length → i < 8 := fun h ↦ by simpa [leBytes] using h
  refine ⟨⟨by omega, fun i hi ↦ ?_, fun _ _ ↦ trivial⟩, ⟨by decide, fun i hi ↦ ?_, fun _ _ ↦ trivial⟩⟩
  · have hi := h8 hi
    show (wrote d n w).get? (0x28000310#64 + BitVec.ofNat 64 i) = _
    rw [low (by omega), ite_eq_left hi]
    simp [leBytes]
    exact UInt8.toNat_inj.1 (by simp)
  · have hi := h8 hi
    have e2 : at' 0x28000300#64 24 + BitVec.ofNat 64 i = 0x28000310#64 + BitVec.ofNat 64 (8 + i) := by
      show 0x28000300#64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i = _
      bv_omega
    rw [e2, low (by omega), ite_eq_right (by omega)]
    have z : ∀ i (h : i < (leBytes 8 0).length), (0 : UInt8) = (leBytes 8 0)[i] := by decide
    exact congrArg some (z i _)

section
variable [Host]

/-- The caller's registers and memory at the call: `s` in RAX, `v` in RDX, `b` in RBP. -/
def mW (G C : Label → Nat) (s v b w : BitVec 64) (n : Nat) : MachineData :=
  { FirstCall.mX G C with regs := { (FirstCall.mX G C).regs with rax := .ofBitVec s, rdx := .ofBitVec v, rbp := .ofBitVec b }, dmem := wrote (FirstCall.dX G C) n w }

end

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- **The call's return address is at no directive of the program**, which ends below `2 ^ 31`. -/
theorem addr_low (j : Nat) : (Host.addrOf j).toBitVec.toNat = SeqHost.bytes ((PlaceHost.placeProg Place.All.codes CallLabels.callLabels ++ lib2).take j) ∧ (Host.addrOf j).toBitVec.toNat < 2 ^ 31 := by
  have e : Host.addrOf j = Int64.ofNat (SeqHost.bytes ((PlaceHost.placeProg Place.All.codes CallLabels.callLabels ++ lib2).take j)) :=
    SeqHost.seq_addr (hb := LibHost.lib_lt (Nat.le_trans (SeqHost.joined_bytes Place.All.codes) Place.All.size_ok) Place.All.few_ok lib2_size) j
  have h1 := LibHost.bytes_take (PlaceHost.placeProg Place.All.codes CallLabels.callLabels ++ lib2) j
  rw [SeqHost.bytes_append, PlaceHost.place_bytes (Nat.le_trans (SeqHost.joined_bytes Place.All.codes) Place.All.size_ok)] at h1
  have h0 : PlaceHost.dataAt = 0x1000000 := rfl
  have h2 := lib2_size
  have h3 := CallHost.call_few
  rw [e, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

theorem noCode_ne (j : Nat) : noCode ≠ Host.addrOf j := fun h ↦ by
  have := (addr_low j).2
  rw [← h] at this
  exact absurd this (by decide)

/-- A mask of no directive changes nothing. -/
theorem mask_none [H : Host] {M : Nat → Prop} [DecidablePred M] (h : ∀ k, ¬ M k) : H.mask M = H := by
  have lay : ∀ {p q : Program} (_ : p = q) (a : Kraken.Layout p) (b : Kraken.Layout q), a.start = b.start → a.instrSize = b.instrSize → a.alignSize = b.alignSize → HEq a b := fun e a b h1 h2 h3 ↦ by
    subst e
    cases a
    cases b
    simp_all
  have hp : maskProg M = H.prog := List.ext_getElem? fun i ↦ by
    rw [maskProg_getElem?]
    cases H.prog[i]? with
    | none => rfl
    | some d => exact congrArg some (ite_eq_right fun hx ↦ h i hx.1)
  have he := lay hp (maskLayout M) H.layout rfl rfl rfl
  have key : ∀ (p' : Program) (l' : Kraken.Layout p') ad' (L' : HostLib p' l') sl', p' = H.prog → HEq l' H.layout → L'.entry = H.library.entry → L'.ans = H.library.ans → Host.mk p' l' ad' L' H.refuses H.tp H.secs sl' = H := by
    obtain ⟨prog, layout, ad, ⟨_, _, _, _⟩, _, _, _, _⟩ := H
    rintro _ _ _ ⟨_, _, _, _⟩ _ rfl hl h1 h2
    cases hl
    cases h1
    cases h2
    rfl
  exact key _ _ _ _ _ hp he rfl rfl

/-- No directive is at the call's return address, so the host with data there is the same one. -/
theorem exit_same : Frozen.P08.exitHost [noCode] = host2 := mask_none fun k hk ↦ noCode_ne k (List.mem_singleton.1 hk).symm

/-- A call that returns on each run does so without passing the return address of Execute's call. -/
private theorem call_off {T : Nat → MachineState} {st : MachineState} {P : MachineState → Prop} (hT : Trace T) (hb : (T 0).data.fsBase = Host.tp) (h : Eventually (step1 Host.exe) P st) (hP : ∀ r, P r → BackFrom st.data r) : CallOff (· ∈ [noCode]) T st P := by
  have h' : ∀ H : Host, H = host2 → Eventually (step1 (@Host.exe H)) P st := by
    rintro _ rfl
    exact h
  exact fun i hi ↦ NativeRustcX64.Eventually.callOff (Bad := (· ∈ [noCode])) (fun _ _ h ↦ h) (by rw [← hi]; exact (hT.base i).trans hb) (h' _ exit_same) hT hP i hi

/-- **The model's library that is code keeps off the return address** in the calls for random bytes of an execution of `host2`. -/
theorem random_off {B : Nat} {T : Nat → MachineState} (hT : Trace T) (hb : (T 0).data.fsBase = Host.tp) : @ProverAsm.Runtime.Hrk.HrkCallsWith (Frozen.P08.exitHost [noCode]) (wrt B) (CallOff (· ∈ [noCode]) T) (fun _ _ _ _ ↦ True) B bumpW anyAnswer := by
  have h := hrkCalls_of_lib dfKept2 entropy2 libc_in B B
  have weak : ∀ {l : Label} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}, (∀ m m', Q m m' → Q' m m') → CallSpec ProverAsm.Runtime.Hrk.Comes l P Q → CallSpec (CallOff (· ∈ [noCode]) T) l P Q' := fun hQ h m hm ↦
    call_off hT hb ((h m hm).mono fun _ h ↦ ⟨h.1, h.2.1, hQ _ _ h.2.2⟩) fun _ h ↦ ⟨h.1, h.2.1⟩
  have key : ∀ H : Host, H = host2 → @ProverAsm.Runtime.Hrk.HrkCallsWith H (wrt B) (CallOff (· ∈ [noCode]) T) (fun _ _ _ _ ↦ True) B bumpW anyAnswer := by
    rintro _ rfl
    exact ⟨h.errno, fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (h.getrandom σ), fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (h.syscall σ), fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (h.read σ), fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, trivial⟩) (h.open64 σ)⟩
  exact key _ exit_same

/-! ## The host with a library beside the program -/

/-- **The host of the examples**: `host2`'s program beside the C library of `Witness/ModelLibrary.lean`, which grants each `malloc` that has room. -/
@[reducible] noncomputable def hostE : Host := hostM (wrt (400 + 1312)) tbP (GrantsM (400 + 1312))

section
variable {rt : Runtime} {tb : BitVec 64} {more : MachineState → MachineState → Prop}

/-- It has `host2`'s labels, addresses and thread. -/
theorem sameM : HostSame (hostM rt tb more) host2 := ⟨labelsM, funext addrM, rfl, rfl⟩

/-- A return address above `2 ^ 31` is at no directive, so the host with data there is the same one. -/
theorem exit_sameM {a : Int64} (ha : 2 ^ 31 ≤ a.toBitVec.toNat) : @Frozen.P08.exitHost (hostM rt tb more) [a] = hostM rt tb more := by
  let _ := hostM rt tb more
  refine mask_none fun k hk ↦ ?_
  have h := (addr_low k).2
  rw [← addrM (rt := rt) (tb := tb) (gives := more), show @Host.addrOf (hostM rt tb more) k = a from List.mem_singleton.1 hk] at h
  omega

/-- No pinned function of the lists is missing there. -/
theorem loadedM : @CodeLoaded (hostM rt tb more) := fun f hf ↦ (List.mem_append.1 hf).elim (@listM rt tb more f) (@moreM rt tb more f)

theorem back_M {a : Int64} (ha : 2 ^ 31 ≤ a.toBitVec.toNat) : ¬ (@Host.library (hostM rt tb more)).entry a := fun h ↦ absurd (lowM h) (Nat.not_lt.2 ha)

/-- **What `KeepsOff` asks**, on each execution: the library answers in one step, so it is at no return address on its way. -/
theorem keepsOffM {p : Thread} (hL : @Library (hostM p.rt p.tb more) p) {a : Int64} (ha : 2 ^ 31 ≤ a.toBitVec.toNat) {r : Nat → MachineState} (hr : @Trace (hostM p.rt p.tb more) r) : @KeepsOff (hostM p.rt p.tb more) p a r bumpW := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := @Meets.calls (hostM p.rt p.tb more) p.rt p.tb bumpW p.rt.budget meetsM r hr (· ∈ [a]) fun _ hb ↦ List.mem_singleton.1 hb ▸ back_M ha
  refine @KeepsOff.mk (hostM p.rt p.tb more) p a r bumpW (by rw [exit_sameM ha]; exact hL) ?_
  have weak : ∀ {l : Label} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}, (∀ m m', Q m m' → Q' m m') → @ProverAsm.Runtime.Hrk.CallSpec (@Frozen.P08.exitHost (hostM p.rt p.tb more) [a]) (CallOff (· ∈ [a]) r) l P Q →
      @ProverAsm.Runtime.Hrk.CallSpec (@Frozen.P08.exitHost (hostM p.rt p.tb more) [a]) (CallOff (· ∈ [a]) r) l P Q' := fun hQ h m hm i hi ↦ (h m hm i hi).imp (fun ⟨b, h1, h2, h3⟩ ↦ ⟨b, h1, ⟨h2.1, h2.2.1, hQ _ _ h2.2.2⟩, h3⟩) id
  exact @ProverAsm.Runtime.Hrk.HrkCallsWith.mk (@Frozen.P08.exitHost (hostM p.rt p.tb more) [a]) _ _ _ _ _ _ e0 (fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (e1 σ)) (fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (e2 σ))
    (fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (e3 σ)) fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, trivial⟩) (e4 σ)

/-- **A call that is proper at `host2` is proper there.** -/
theorem proper_M {p : Thread} {K : BitVec 64 → Prop} {σ : RtState} {a : Args} {m : MachineData} (h : @Proper host2 p K σ a m) (ha : 2 ^ 31 ≤ (retOf m).toBitVec.toNat) : @Proper (hostM rt tb more) p K σ a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, -, h12, h13, h14, h15, h16⟩ := h
  refine @Proper.mk (hostM rt tb more) p K σ a m h1 h2 h3 h4 h5 h6 h7 h8 (fun f _ k _ i _ e ↦ ?_) (h10.trans sameM.tp.symm) (back_M ha) h12 h13 h14 h15 h16
  have h := (addr_low (k + i)).2
  rw [← addrM (rt := rt) (tb := tb) (gives := more), ← e] at h
  omega

end

theorem noCode_high : 2 ^ 31 ≤ noCode.toBitVec.toNat := by decide

/-- **The thread of the examples**: the witness's runtime with 1712 bytes of stack for the library. -/
abbrev thrE : Thread := ⟨wrt (400 + 1312), tbP, PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel, 0x20000⟩

host_same Closed.Thread.file Closed.Placement Closed.Started Closed.Between Closed.Inv

/-- The kept bytes of the process are the same there. -/
theorem file_M {rt : Runtime} {tb : BitVec 64} {more : MachineState → MachineState → Prop} {p : Thread} : @Thread.file (hostM rt tb more) p = @Thread.file host2 p := by rw [Closed.Thread.file.hostSame _ _ sameM]

/-- **The library and the runtime's code there**, for the thread of the examples. -/
theorem library_E : @Library hostE thrE :=
  @Library.mk hostE _ (answersM _) (codeM (rt := wrt (400 + 1312)) (current2 _) (fun _ ↦ trivial) (DrainWalk.ownFixed_witness _) (Sl := 400) (lib := 0) (Sc := 400 + 416) (by omega) (by omega) (Nat.le_refl _) (by
    unfold ProverAsm.Runtime.Spawn.StackLeft ProverAsm.Runtime.Spawn.threadStack
    decide) _) (getenvM _ _)

private theorem slot_low {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : (gotAddr l + BitVec.ofNat 64 i).toNat < 0x2000 := by
  obtain ⟨e, h1, h2⟩ := hostFacts2.slot l (List.mem_append_right _ hl)
  rw [e]
  bv_omega

/-- What the caller writes is off the prover's data. -/
private theorem written_far {q : BitVec 64} (hq : Written q) : ¬ ProverAsm.Statement.TranscriptTier.InRegions (imageRegions pinnedImage tbP) q := fun ⟨r, hr, hx⟩ ↦ by
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  unfold Written at hq
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨A, e, h⟩ := LaterCall.regionL hostFacts2 hX hr
    rw [e] at hx
    have := rgN hx (by omega)
    omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    obtain ⟨A, e, h1, h2⟩ := EntryProve.cell_at hostFacts2 (List.mem_map.2 ⟨c, (List.append_nil proveImageAll.locals) ▸ hc, rfl⟩)
    rw [e] at hx
    have := rgN hx (by omega)
    omega

/-- The call's input, output and stack, in the memory that the caller leaves. -/
private theorem written_input (B n : Nat) (w : BitVec 64) :
    ProveInput { bF 0 B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with m0 := { FirstCall.mX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with dmem := wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) n w } } wInput argR := by
  have V := inputF (k := 0) (B := B) hostFacts2
  have slots : ∀ l ∈ runtimeSyms, ProverAsm.Runtime.WordAt (wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) n w) (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := fun l hl ↦
    (V.rt.2.2.2.2.1.1 l hl).1.of_agree fun i hi ↦ wrote_same fun hw ↦ by
      have h := slot_low hl hi
      unfold Written at hw
      omega
  exact FaultInput.proveInput_dmem (d := wrote (FirstCall.dX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) n w) V wrote_some
    (ProverX64V3Clmul.Shim.InputAt.congr V.input fun q hq ↦ wrote_same fun hw ↦ by
      unfold argR at hq
      unfold Written at hw
      omega)
    (fun i hi ↦ wrote_same fun hw ↦ by
      have e : (0x28000300#64 + BitVec.ofNat 64 i).toNat = 0x28000300 + i := by bv_omega
      have hw : Written (0x28000300#64 + BitVec.ofNat 64 i) := hw
      unfold Written at hw
      omega)
    (fun q hq ↦ wrote_same fun hw ↦ by
      refine EntryLoaded.not_own (q := q) ?_ hq
      unfold Written at hw
      omega) rfl slots

/-- **The process and the caller at a first call**, as far as they speak of the data only: the process starts at `m0`, the caller writes (`Between`), and its call from `m` is proper. RAX, RDX and RBP are any words, as they are at a call, and so is one word high in the caller's stack; the words that the
result goes to hold `n` and `0`. -/
theorem written_state (s v b w : BitVec 64) (n : Nat) : ∃ (σ : RtState) (m0 m : MachineData) (a : Args), Placement thrE ∧ Started thrE σ m0 ∧ Between thrE thrE.file σ m0 σ m ∧ Proper thrE thrE.file σ a m ∧
    retOf m = noCode ∧ PoolUninit m.dmem ∧ a.x = wInput ∧ a.R = argR ∧ a.buf = 0 ∧ a.cap = 0 ∧ m = mW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) s v b w n ∧ σ = σ0 ∧ a.n = Shim.frameSize + 130160 := by
  let B : Nat := 400 + 1312
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  have I := loadedF hostFacts2 hX
  rw [← stack_eqF (k := 0) (B := B)] at I
  have V := inputF (k := 0) (B := B) hostFacts2
  have hx := exec_link windows2
  have hret : retOf (mW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) s v b w n) = noCode := retOf_word (wrote_ret _ n w (k := 0) (by decide))
  have V' := written_input B n w
  have far : ∀ q, Written q → _ := fun q hq ↦ written_far hq
  have got : ∀ q, Written q → GotApart q 1 := fun q hq l hl i hi hx ↦ by
    have h := slot_low hl hi
    rw [ProverAsm.Runtime.BarFix.one hx] at h
    unfold Written at hq
    omega
  refine ⟨σ0, FirstCall.mX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), _, ⟨wInput, argR, 0#64, 0, Shim.frameSize + (bF 0 B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).S⟩,
    ?_, ?_, ?_, ?_, hret, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨I.link, I.held.cellsNoWrap, I.held.cellsGot, I.held.cellsOff, I.held.cellsApart, hx.path⟩, fun l hl ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact fun h ↦ Nat.ne_of_gt hx.tablePos (congrArg BitVec.toNat h)
      · exact tables_pos windows2, hx.tableAt⟩
  · exact {
      file := I.file
      loader := I.loader
      there := fun r hr ↦ (List.mem_append.1 hr).elim (fun hr ↦ (I.held.held r hr).1) fun hr ↦ (I.held.cells r hr).1
      apart := fun q ⟨r, hr, hq⟩ ↦ (List.mem_append.1 hr).elim (fun hr ↦ ⟨((I.held.held r hr).2 q hq).1, ((I.held.held r hr).2 q hq).2.1⟩) fun hr ↦ ⟨((I.held.cells r hr).2 q hq).1, ((I.held.cells r hr).2 q hq).2.1⟩
      fresh := I.first
      thread := startX hostFacts2
      hole := V.hole
      library := ⟨V.rt.2.1, V.rt.2.2.1, V.rt.2.2.2.2.1⟩ }
  · exact {
      quiet := ⟨⟨rfl, rfl⟩, V'.rt.2.2.1, fun q hq ↦ wrote_same fun hw ↦ hq.elim (far q hw) fun h ↦ h (got q hw), fun q hq ho ↦ hq.elim
        (fun ⟨r, hr, hx⟩ ↦ (List.mem_append.1 hr).elim (fun hr ↦ ((I.held.held r hr).2 q hx).1 ho) fun hr ↦ ((I.held.cells r hr).2 q hx).1 ho)
        (fun h ↦ h fun l hl i hi hx ↦ V.rt.2.2.2.2.1.1 l hl |>.2.2 i hi (ProverAsm.Runtime.BarFix.one hx ▸ ho)), fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
      hole := V'.hole
      library := ⟨V'.rt.2.1, V'.rt.2.2.1, V'.rt.2.2.2.2.1⟩ }
  · exact {
      valid := CallInput.valid_input
      hints := (by decide +kernel : ProverAsm.Model.Segments.eventsFit wInput.adv = true)
      input := V'.input
      output := V'.output
      width := (by decide : 0 < 2 ^ 32)
      wrap := V.outWrap
      align := V'.align
      flag := V'.df
      outside := fun f _ k _ i _ ↦ by
        rw [hret]
        exact noCode_ne _
      thread := rfl
      back := fun h ↦ h
      stack := V'.rt.1
      room := by
        refine ⟨?_, ?_⟩
        · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
          show 400 + 1312 + 32768 ≤ 130160
          omega
        · show 400 + 1312 + 8224 ≤ 0x20000
          omega
      apart := ⟨fun q hq ↦ ⟨(V.areas q hq).1, (V.areas q hq).2.1, (V.areas q hq).2.2.1⟩, fun q hq ↦ ⟨(V.out q hq).1, (V.out q hq).2.1⟩, fun q hq ↦ (V.buf q hq).1⟩
      own := fun q hq ↦ by
        have key : ∀ r ∈ imageRegions pinnedImage tbP, InRange r.1 r.2 q → False := fun r hr hx ↦ by
          have h := (List.mem_append.1 hr).elim (fun hr ↦ (I.held.held r hr).2 q hx) fun hr ↦ (I.held.cells r hr).2 q hx
          refine h.2.2 ?_
          rcases hq with hq | hq | hq | hq
          · exact .inl hq
          · exact .inr (.inl hq)
          · exact .inr (.inr (.inl (by simpa using hq)))
          · exact .inr (.inr (.inr hq))
        have no : ¬ InRange (0#64 : BitVec 64) (8 * 0) q := by simp [InRange]
        refine ⟨?_, fun hK ↦ hK.elim (fun ⟨r, hr, hx⟩ ↦ key r hr hx) fun hg ↦ hg ?_⟩
        · rcases hq with hq | hq | hq | hq
          · exact (V.areas q hq).2.2.2
          · exact (V.out q hq).2.2
          · exact absurd hq no
          · exact V.rt.2.2.2.1 q hq
        · rcases hq with hq | hq | hq | hq
          · exact V.got q (.inl hq)
          · exact V.got q (.inr (.inl hq))
          · exact absurd hq no
          · exact fun l hl i hi hx ↦ V.rt.2.2.2.2.2 l hl i hi (by
              rw [ProverAsm.Runtime.BarFix.one hx] at *
              exact hq)
      heap := fun _ h ↦ nomatch h }
  · refine (I.first.once (poolLabel, 8) (by decide +kernel)).of_agree fun i hi ↦ wrote_same fun hw ↦ ?_
    have hm : poolLabel ∈ LaterCall.windowLabels := by decide +kernel
    have e := hX poolLabel hm
    have h1 := LaterCall.few_windows
    have h2 := List.idxOf_lt_length_of_mem hm
    unfold ImageWindows.idxAddr at e
    unfold Written at hw
    rw [e] at hw
    bv_omega

/-- **The premises of `ExecuteCorrect` hold together** at a first call of a process, beside the library: those on the data as in `written_state`, and on each execution what the library does. -/
theorem written_call (s v b w : BitVec 64) (n : Nat) : ∃ (σ : RtState) (m0 m : MachineData) (a : Args), (letI : Host := hostE; CodeLoaded ∧ Placement thrE ∧ Library thrE ∧ Started thrE σ m0 ∧ Between thrE thrE.file σ m0 σ m ∧ Proper thrE thrE.file σ a m ∧
      (∀ r, Trace r → KeepsOff thrE noCode r bumpW) ∧ PoolUninit m.dmem) ∧ retOf m = noCode ∧ a.x = wInput ∧ a.R = argR ∧ a.buf = 0 ∧ a.cap = 0 ∧ m = mW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) s v b w n ∧ σ = σ0 ∧ a.n = Shim.frameSize + 130160 := by
  obtain ⟨σ, m0, m, a, h1, h2, h3, h4, hr, h5, h6⟩ := written_state s v b w n
  refine ⟨σ, m0, m, a, ⟨loadedM, ?_, library_E, ?_, ?_, ?_, fun r hr ↦ keepsOffM library_E noCode_high hr, ?_⟩, hr, h6⟩
  · rw [Closed.Placement.hostSame _ _ sameM]; exact h1
  · rw [Closed.Started.hostSame _ _ sameM]; exact h2
  · rw [Closed.Between.hostSame _ _ sameM, file_M]; exact h3
  · rw [file_M]; exact proper_M h4 (hr ▸ noCode_high)
  · rw [labelsM]; exact h5

/-- **The premises of `ExecuteCorrect` hold together** at a first call of a process, on one execution. -/
theorem proper_call : ∃ (_ : Host) (p : Thread) (σ : RtState) (m0 m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64), CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m0 ∧ Between p p.file σ m0 σ m ∧ Proper p p.file σ a m ∧
    Trace r ∧ r 0 = ⟨m, Kraken.label! executeLabel⟩ ∧ KeepsOff p (retOf m) r e ∧ PoolUninit m.dmem ∧ ∃ ex, a.x.execution = .ok ex := by
  obtain ⟨σ, m0, m, a, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hR, hx, -⟩ := written_call 0 0 0 0 0
  obtain ⟨T, hT, hT0⟩ := traceG (tb := tbP) (B := 400 + 1312) ⟨m, @Kraken.Labels.label! (@instLabelsOfHost hostE) executeLabel⟩
  exact ⟨hostE, thrE, σ, m0, m, a, T, _, h1, h2, h3, h4, h5, h6, hT, hT0, hR ▸ h7 T hT, h8, hx ▸ CallInput.executes⟩

/-- **There is a legal call.** -/
theorem legal_call : ∃ (_ : Host) (c : Call), AllPlaced ∧ c.Legal := by
  obtain ⟨_, p, σ, m0, m, a, -, -, hl, hL, hB, hS, hQ, hC, -⟩ := proper_call
  obtain ⟨c, hc, -⟩ := legal_of hL hB (inv_step (inv_start hL hS) hQ) hC
  exact ⟨_, c, ⟨fun f hf ↦ hl f (List.mem_append_left _ hf), fun f hf ↦ hl f (List.mem_append_right _ hf)⟩, hc⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.proper_again
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.written_call
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.proper_call
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.legal_call

import ProverX64V3Clmul.Runtime.Witness.Joint.Got
import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
import ProverAsm.Contract.Layout.F64Inv
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Witness.CallState
import ProverAsm.Witness.RetSink

/-!
# C1.01, C1.03 and C12.14 on the joint host

Each of these theorems takes the placed code of its function, and its conclusion is a contract from a precondition. So
each example has the placements, a state that meets the precondition, and the call's return from that state:

- C1.01 (`clmul_spec`): `verifier::field::clmul`, with its constants in the image and 48 bytes of stack;
- C1.03 (`inv_spec`): `F64::inv` with `Frobenius`, its two tables in the image;
- C12.14 (`onceCallState_spec`, `onceCall_spec`): `Once::call` on a word `3` (not run yet), with a closure that is one
  `retq` of the program. The closure returns, no call stops, and the word is `0` at the end.

The states have the memory of a process with a pool of two threads (`TwoState.dT`), RSP `0x20100008`, and the call's
data at `0x20002000` and `0x20003020`. They are built: no run is shown to reach them.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.EntryLoaded
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState
open ProverAsm.Witness.RetSink (retD afterRet afterRet_rsp afterRet_saved)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

section
variable [End]

/-- A call with the data `es`: RSP `0x20100008`. -/
def mCall (es : List Commit.Ent) (rdi rsi rdx : BitVec 64) : MachineData where
  regs := { rsp := 0x20100008, rdi := UInt64.ofBitVec rdi, rsi := UInt64.ofBitVec rsi, rdx := UInt64.ofBitVec rdx }
  dmem := dT slotOf (startOf cellsAt) es
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mCall_rsp (es : List Commit.Ent) (rdi rsi rdx : BitVec 64) : (rspOf (mCall es rdi rsi rdx)).toNat % 16 = 8 := by
  rw [show rspOf (mCall es rdi rsi rdx) = 0x20100008#64 from rfl]
  decide

theorem mCall_stack {es : List Commit.Ent} {rdi rsi rdx : BitVec 64} {S : Nat} (hS : S ≤ 65536) :
    StackAt (mCall es rdi rsi rdx) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩

omit [End] in
theorem no_data : Data [] := ⟨by simp, by decide, by simp⟩

end

/-- **C1.01 on the joint host**: `clmul` returns the product of `3` and `5`. -/
theorem c101_joint : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Verifier.FieldClmul.code k ∧
    ProverAsm.Bus.X64.LayoutTables.ClmulPre 48 m ∧ reg m .rdi = 3#64 ∧ reg m .rsi = 5#64 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ProverAsm.Bus.X64.LayoutTables.ClmulPost 48 m st.data)
      ⟨m, Kraken.label! ProverAsm.Bus.X64.LayoutTables.clmulLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS (f := Place.Verifier1.fFieldClmul) (Place.Lists.in_Verifier1 (List.mem_of_getElem?
    (show Place.Verifier1.fns[3]? = some Place.Verifier1.fFieldClmul from rfl))) (by decide +kernel)
  have hs := mCall_stack (es := []) (rdi := 3) (rsi := 5) (rdx := 0) (S := 48) (by decide)
  have hp : ProverAsm.Bus.X64.LayoutTables.ClmulPre 48 (mCall [] 3 5 0) :=
    ⟨(hs.rtPre factsS no_data rfl).1, hs.tables factsS no_data rfl (by decide +kernel)⟩
  exact ⟨k, _, hk, hp, rfl, rfl, ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hk (Nat.le_refl 48) _ hp⟩

/-- `F64::inv`'s two tables are in the image. -/
theorem inv_tables_in : ∀ t ∈ ProverAsm.Contract.Layout.F64Inv.invTables, t ∈ proveImageAll.tables := fun _ ht =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    ((List.mem_cons.mp ht).elim (fun h => List.mem_append_right _ (List.mem_singleton.mpr h)) (List.mem_append_left _)))))

/-- One state meets `F64::inv`'s precondition. -/
theorem inv_pre [End] : ProverX64V3Clmul.Field.Inv.InvPre (mCall [] 3 0 0) :=
  have hs := mCall_stack (es := []) (rdi := 3) (rsi := 0) (rdx := 0) (S := 184) (by decide)
  ProverAsm.Contract.Layout.F64Inv.invPre_of (S := 184)
    ⟨(hs.rtPre factsS no_data rfl).1, by decide, mCall_rsp _ _ _ _, hs.tables factsS no_data rfl inv_tables_in⟩

/-- **C1.03 on the joint host**: `F64::inv` returns the inverse of `3`. -/
theorem c103_joint : ∃ (k kf : Nat) (m : MachineData), Placed ProverX64V3Clmul.Field.F64Inv.code k ∧
    Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kf ∧ ProverX64V3Clmul.Field.Inv.InvPre m ∧ reg m .rdi = 3#64 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ProverX64V3Clmul.Field.Inv.InvPost m st.data)
      ⟨m, Kraken.label! ProverX64V3Clmul.Field.F64Inv.entryLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Field_F64Inv
  obtain ⟨kf, hf⟩ := placedS_Field_Gf264Frobenius
  exact ⟨k, kf, mCall [] 3 0 0, hk, hf, inv_pre, rfl, ProverX64V3Clmul.Field.Inv.inv_spec hk hf _ inv_pre⟩

/-! ## `Once::call` -/

section

theorem site_ret : ∃ k : Nat, Host.prog[k]? = some retD :=
  site_of (f := Place.Verifier1.fFieldClmul) (Place.Lists.in_Verifier1 (List.mem_of_getElem?
    (show Place.Verifier1.fns[3]? = some Place.Verifier1.fFieldClmul from rfl))) (by decide +kernel) (by decide +kernel)

/-- The `Once` word, `3`, at `0x20002000`, and the closure's address at `32` of its vtable at `0x20003000`. -/
def esOnce (f : Int64) : List Commit.Ent :=
  [(0x20002000#64, 4, [3, 0, 0, 0]), (0x20003020#64, 8, Commit.w f.toBitVec.toNat)]

theorem data_once (f : Int64) : Data (esOnce f) where
  len := by simp [esOnce, Commit.w, NativeRustc.length_wordBytes]
  lay := by
    show Commit.LayOk [(0x20002000#64, 4), (0x20003020#64, 8)]
    decide
  area := by
    simp only [esOnce, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

variable [End]

/-- The state at the call: RDI the `Once`, RSI the closure's data, RDX its vtable. -/
abbrev mOnce (f : Int64) : MachineData := mCall (esOnce f) 0x20002000 0x20002000 0x20003000

theorem once_word (f : Int64) : WordAt (mOnce f).dmem (0x20002000#64) 4 3 :=
  wordAt_of_digits (by decide) fun i hi => by
    refine (dT_holds (G := slotOf) (C := startOf cellsAt) (data_once f) _ List.mem_cons_self i hi).trans ?_
    rcases i with _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

/-- **`OncePre` holds at the call**, with 64 bytes of stack for the closure. -/
theorem once_pre (f : Int64) : OncePre (wrt 64) 64 sT f (mOnce f) := by
  have hD := data_once f
  have hF := factsS
  have hs : StackAt (mOnce f) (64 + onceFrame) 0x200F0008 0x20100008 := mCall_stack (by decide)
  obtain ⟨e, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
  have hin : ∀ {q : BitVec 64}, InRange 0x20002000#64 4 q → 0x20002000 ≤ q.toNat ∧ q.toNat < 0x20002004 := fun h =>
    rgN (A := 0x20002000) (n := 4) h (by decide)
  refine ⟨hs.rtPre hF hD rfl, rfl, mCall_rsp _ _ _ _, .inl (once_word f), show NoWrap 0x20002000#64 4 by unfold NoWrap; decide, fun p hp => ⟨fun ho => ?_, fun hx => ?_⟩,
    got_free hF fun q hq => ?_, ?_, show NoWrap 0x20003020#64 8 by unfold NoWrap; decide, fun p hp => ⟨fun hx => ?_, fun hx => ?_⟩, ⟨?_, ?_, fun i hi hx => ?_⟩, ?_⟩
  · have := hin hp
    have := (own_at ho).1
    omega
  · have := hin hp
    have := hs.inside hx
    omega
  · have := hin hq
    omega
  · have h := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat f.toBitVec.toNat) (dT_holds (G := slotOf) (C := startOf cellsAt) hD
      (0x20003020#64, 8, Commit.w f.toBitVec.toNat) (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _)] at h
  · have := rgN (A := 0x20003020) (n := 8) hp (by decide)
    have := hs.inside hx
    omega
  · have := rgN (A := 0x20003020) (n := 8) hp (by decide)
    have := hin hx
    omega
  · rw [e]
    exact dT_mapped hD (by omega)
  · rw [e]
    unfold NoWrap
    rw [nat_ofNat (by omega)]
    omega
  · have := hs.inside hx
    rw [e, nat_add (by omega)] at this
    omega
  · rw [e]
    unfold Apart
    rw [nat_ofNat (by omega)]
    right
    show slotOf "__errno_location" + 8 ≤ (0x20002000#64).toNat
    have : (0x20002000#64).toNat = 0x20002000 := by decide
    omega

omit [End] in
/-- **The closure's run**: one `retq`. -/
theorem ret_run {k : Nat} (hk : Host.prog[k]? = some retD) {σ : RtState} {m1 : MachineData} (h : RtPre (wrt 64) 64 σ m1) :
    Eventually (step1 Host.exe) (fun st ↦ st = ⟨afterRet m1, retOf m1⟩) ⟨m1, Host.addrOf k⟩ := by
  have hs := h.1
  have hslot : Mapped m1.dmem (rspOf m1) 8 := fun i hi => by
    have := hs.2.2 (64 + i) (by omega)
    rwa [show rspOf m1 - BitVec.ofNat 64 64 + BitVec.ofNat 64 (64 + i) = rspOf m1 + BitVec.ofNat 64 i by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  exact NativeRustcX64.Eventually.bind (Kraken.Effects.AllAcc.step1 (step1Acc_iff.mpr (retq_step (Rd := fun _ => True) (Wr := fun _ => False)
    (post := fun st => st = ⟨afterRet m1, retOf m1⟩) hk hslot hs.2.1 (fun _ _ => trivial) rfl))) fun st h => .done _ h

end

/-- **C12.14 on the joint host** (`onceCallState_spec`): the call of `Once::call` with a closure that returns at once. -/
theorem c1214_state_joint : ∃ (k : Nat) (f : Int64) (σ : RtState) (m : MachineData),
    Placed ProverX64V3Clmul.Isa.OnceCall.code k ∧
    (∀ m1, OnceStateCallback (wrt 64) 64 σ m m1 → Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m1 ∧
      rspOf st.data = rspOf m1 + 8#64 ∧ (∃ w, OnceStateReturn σ w m m1 st.data) ∧ st.data = afterRet m1) ⟨m1, f⟩) ∧
    OncePre (wrt 64) 64 σ f m ∧ WordAt m.dmem (reg m .rdi) 4 3 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      OnceStatePost (wrt 64) 64 σ (fun _ m1 m2 ↦ m2 = afterRet m1) m st.data) ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Isa_OnceCall
  obtain ⟨i, hi⟩ := site_ret
  have hcl : ∀ m1, OnceStateCallback (wrt 64) 64 sT (mOnce (Host.addrOf i)) m1 → Eventually (step1 Host.exe) (fun st ↦
      st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧ (∃ w, OnceStateReturn sT w (mOnce (Host.addrOf i)) m1 st.data) ∧
      st.data = afterRet m1) ⟨m1, Host.addrOf i⟩ := fun m1 h1 => (ret_run hi h1.1.2.2.2.2.2.2).mono fun st e => by
    subst e
    exact ⟨rfl, afterRet_rsp m1, ⟨0, ⟨afterRet_saved m1, fun _ _ h => h⟩, h1.1.2.2.2.1, fun _ _ => rfl, h1.2.2.1,
      fun _ _ h => h⟩, rfl⟩
  have hp := once_pre (Host.addrOf i)
  exact ⟨k, _, sT, _, hk, hcl, hp, once_word _, (OnceWalk.onceCallState_spec hk (fun _ => False) sT _ (fun m => m = mOnce (Host.addrOf i)) _
      (fun m e m1 h1 => (by subst e; exact (hcl m1 h1).mono fun _ h => .inl h)) _ ⟨rfl, hp⟩).mono fun _ h =>
        h.resolve_right id⟩

/-- **C12.14 on the joint host** (`onceCall_spec`): the same call. The closure leaves the word, and the call ends with the
word `0`. -/
theorem c1214_joint : ∃ (k : Nat) (f : Int64) (σ : RtState) (m : MachineData), Placed ProverX64V3Clmul.Isa.OnceCall.code k ∧
    (∀ m1, OnceCallback (wrt 64) 64 σ m m1 → Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m1 ∧
      rspOf st.data = rspOf m1 + 8#64 ∧ OnceReturn σ m m1 st.data ∧ st.data = afterRet m1) ⟨m1, f⟩) ∧
    OncePre (wrt 64) 64 σ f m ∧ WordAt m.dmem (reg m .rdi) 4 3 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ WordAt st.data.dmem (reg m .rdi) 4 0)
      ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Isa_OnceCall
  obtain ⟨i, hi⟩ := site_ret
  have hcl : ∀ m1, OnceCallback (wrt 64) 64 sT (mOnce (Host.addrOf i)) m1 → Eventually (step1 Host.exe) (fun st ↦
      st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧ OnceReturn sT (mOnce (Host.addrOf i)) m1 st.data ∧
      st.data = afterRet m1) ⟨m1, Host.addrOf i⟩ := fun m1 h1 => (ret_run hi h1.2.2.2.2.2.2).mono fun st e => by
    subst e
    exact ⟨rfl, afterRet_rsp m1, ⟨⟨afterRet_saved m1, fun _ _ h => h⟩, h1.2.2.2.1, fun _ _ => rfl, fun _ _ h => h⟩, rfl⟩
  have hp := once_pre (Host.addrOf i)
  have hw := once_word (Host.addrOf i)
  have h := OnceWalk.onceCall_spec hk (fun _ => False) sT _ (fun m => m = mOnce (Host.addrOf i)) (fun _ m1 m2 => m2 = afterRet m1)
    (fun m e m1 h1 => (by subst e; exact (hcl m1 h1).mono fun _ h => .inl h)) _ ⟨rfl, hp⟩
  refine ⟨k, _, sT, _, hk, hcl, hp, hw, h.mono fun _ h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.resolve_right fun h => h.2
  obtain ⟨_, _, _, _, _, _, h0, _⟩ := h3.2.2.1 hw
  exact ⟨h1, h2, h0⟩

#guard_axioms c101_joint
#guard_axioms c103_joint
#guard_axioms c1214_state_joint
#guard_axioms c1214_joint

end ProverX64V3Clmul.Runtime.Witness.Joint

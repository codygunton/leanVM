module

public import ProverAsm.Runtime.X64.Eprint.Main
public import ProverAsm.Runtime.X64.Eprint.Ends
import all ProverAsm.Runtime.X64.Eprint.Main
import ProverAsm.Heavy

/-!
# `__eprint` with the writer for `stderr` proved

- **`eprint_message`**: `__eprint` for a message of literals and arguments returns, or it is at its stop after a call of `write` that failed.
- **`eprint_ends`**: in one given execution it returns, or it is at its stop after a call of `write` that this execution made and that
  failed, or a call of `write` for the descriptor 2 has no return, or `EINTR` comes for ever (`EprintStuck`).

The premises are the C library's contracts and those of the functions of the message's arguments (`ArgOk`). Stack: 112 bytes for
`__eprint`, 112 for `core::fmt::write`, and `Sa` for each argument's function and for `write_str`, at least 112 and what a call of the
library may use.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (BackFrom Trace CallThen)
open ProverX64V3Clmul.Runtime.StdioEprint (code entryLabel)

/-- **`t` is in the call of `core::fmt::write` that `__eprint` made at the place `i`, and stays there**: a call of `write` for the descriptor 2
has no return, or `EINTR` comes for ever. -/
@[expose] public def EprintStuck [Host] (t : Nat → MachineState) (e : BitVec 64) (i : Nat) : Prop :=
  ∃ kc c, NativeRustcX64.Placed code kc ∧ retOf c = Host.addrOf (kc + 59) ∧ t i = ⟨c, Kraken.label! fmtWriteLabel⟩ ∧
    ((∃ k, i ≤ k ∧ WriteBlocked t c k) ∨ WriteEndless t i c e)

public section

variable [Host] {rt : Runtime} {S S0 S1 Sa k kf ks ka ki : Nat} {σ : RtState} {tb e T A : BitVec 64} {ps : List FmtPiece} {xs : List Arg}
  {m : MachineData}

/-- **`__eprint` for a message returns, or it stops after a failed `write`** that a run from its entry to this stop makes. -/
theorem eprint_message {R : Retries rt} (hS : 112 + S0 ≤ S) (hS0 : 112 + Sa ≤ S0) (hSa : 112 + S1 ≤ Sa) (hp : NativeRustcX64.Placed code k)
    (hC : WriterCode kf ks ka ki) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr") (W : WriteCalls rt Comes R.Lowers S1 e)
    (hM : Shape A ps xs) (hxs : ∀ x ∈ xs, ArgOk rt Comes R.Lowers R.Left Sa e x) (E : EprintPre rt S σ tb (message T A ps xs) m) :
    Eventually (step1 Host.exe) (fun st ↦ (BackFrom m st ∧ EprintPost rt S σ tb m st.data) ∨
      AtStderrCause e ⟨m, Kraken.label! entryLabel⟩ st) ⟨m, Kraken.label! entryLabel⟩ :=
  eprint_cause hS hp htls hplt (fmtWriteSpec W hC hS0 hSa hM hxs) σ m E

/-- **`__eprint` in one given execution, with each of its ends named.** -/
theorem eprint_ends {t : Nat → MachineState} {p : Nat} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hS : 112 + S0 ≤ S) (hS0 : 112 + Sa ≤ S0) (hSa : 112 + S1 ≤ Sa)
    (hp : NativeRustcX64.Placed code k) (hC : WriterCode kf ks ka ki) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (W : WriteCalls rt (CallThen t) (fun _ _ _ _ ↦ True) S1 e) (hM : Shape A ps xs)
    (hxs : ∀ x ∈ xs, ArgOk rt (CallThen t) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) Sa e x)
    (E : EprintPre rt S σ tb (message T A ps xs) m) (h0 : t p = ⟨m, Kraken.label! entryLabel⟩) :
    (∃ j, p < j ∧ BackFrom m (t j) ∧ EprintPost rt S σ tb m (t j).data) ∨ (∃ j, StderrAt t p e j) ∨ ∃ i, p ≤ i ∧ EprintStuck t e i := by
  obtain ⟨i, h1, h2, hret, σ1, hL⟩ := (to_write E hS hp htls hplt).along_trace ht hbase h0
  have hi : t i = ⟨(t i).data, Kraken.label! fmtWriteLabel⟩ := by rw [← h2]
  rcases fmtWriteEnds ht hbase W hC hS0 hSa hM hxs σ1 _ i (E.write_pre hS hL) hi with ⟨j, h3, hb, hq⟩ | hn
  · obtain ⟨n, h4, h5 | ⟨h5, c, r, ⟨a, b, h6, h7, h8, h9, h10⟩, h11⟩⟩ := (from_write E hS hp hL hret hb hq).along_trace ht hbase rfl
    · exact .inl ⟨n, by omega, h5⟩
    · exact .inr (.inl ⟨n, by omega, h5, c, r, ⟨a, b, by omega, h7, by omega, h9, h10⟩, h11⟩)
  · exact .inr (.inr ⟨i, h1, k, _, hp, hret, hi, hn⟩)

end

#guard_axioms eprint_message
#guard_axioms eprint_ends

end ProverAsm.Runtime.Eprint

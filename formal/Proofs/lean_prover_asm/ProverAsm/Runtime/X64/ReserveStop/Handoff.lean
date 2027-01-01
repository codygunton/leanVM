module

public import ProverAsm.Runtime.X64.ReserveStop.Caller

/-!
# Where a caller's run is when its reserve calls can still stop

A caller that makes several calls, each of which may stop in its own `do_reserve_and_handle`, asks for
the run to reach its goal `Q` or one of those reserve entries, with the arms of `reserve_stop`
(`ReserveCases`) whose block arm goes on to the same question for the calls still to come.

`HandoffN kr kf AR Q n`: `Q`, or (`AR`, a reserve entry of the caller, its header at RDI and
`ReserveCases` whose continuation is `HandoffN … Q (n - 1)`); `n` bounds the reserve calls still to come.
`HandoffN.map` changes `Q`, `HandoffN.succ` adds a level.

`ReserveAtK kr kf ra K s`: `s` is at the reserve (placed at `kr`) entered from the return address `ra`
with RDX `24`, a live header at RDI, and the arms of `reserve_stop` ending in `K`.
`CalleeStop` (with `ProverAsm.Runtime.RetOf`, the return as a contract says): the shape of a callee's contract with its stops told apart: the return as `Q` says, or
`ReserveAtK` of that return, or `W`. `ReserveAtK.toHandoff` turns such a stop into one level of `HandoffN`.
-/

namespace ProverAsm.Runtime.X64.ReserveStop

open NativeRustcX64 ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime (RetOf)

@[expose] public section

variable [Host]

/-- `s` is at the entry of the reserve at `kr`, called from the return address `ra`, with a live
header at RDI, and the arms of `reserve_stop` end in `K`. -/
def ReserveAtK (kr kf ra : Nat) (K : MachineState → Prop) (s : MachineState) : Prop :=
  s.pc = Host.addrOf kr ∧ retOf s.data = Host.addrOf ra ∧ reg s.data .rdx = 24#64 ∧
    ∃ h, RawVecAt s.data.dmem (reg s.data .rdi) h ∧ ReserveCases kr kf h K s

/-- The run is at the entry of the reserve (placed at `kr`) from a call of the WHIR body's `grind`
(return address `kg + 499`) or of `send` (`ks + 28`, `fromSend`) or `add_scalar` (`ka + 60`), RDX `24`. -/
def AtWhirReserve (kr ks ka kg : Nat) (fromSend : Bool) (s : MachineState) : Prop :=
  s.pc = Host.addrOf kr ∧ reg s.data .rdx = 24#64 ∧
    (retOf s.data = Host.addrOf (kg + 499) ∨
      (if fromSend then retOf s.data = Host.addrOf (ks + 28) else retOf s.data = Host.addrOf (ka + 60)))

/-- **The goal `Q` with `n` reserve calls still to come.** -/
def HandoffN (kr kf : Nat) (AR : MachineState → Prop) (Q : MachineState → Prop) :
    Nat → MachineState → Prop
  | 0, s => Q s
  | n + 1, s => Q s ∨ (AR s ∧ ∃ h, RawVecAt s.data.dmem (reg s.data .rdi) h ∧
      ReserveCases kr kf h (HandoffN kr kf AR Q n) s)

variable {kr kf : Nat} {AR : MachineState → Prop} {Q Q' : MachineState → Prop}

theorem HandoffN.map (hQ : ∀ s, Q s → Q' s) (n : Nat) (s : MachineState)
    (h : HandoffN kr kf AR Q n s) : HandoffN kr kf AR Q' n s := by
  induction n generalizing s with
  | zero => exact hQ s h
  | succ n ih =>
    rcases h with h | ⟨a, hh, hr, hc⟩
    · exact Or.inl (hQ s h)
    · exact Or.inr ⟨a, hh, hr, hc.bind fun r hr => .done _ (ih r hr)⟩

theorem HandoffN.of_q {s : MachineState} (h : Q s) (n : Nat) : HandoffN kr kf AR Q n s := by
  cases n with
  | zero => exact h
  | succ n => exact Or.inl h

theorem HandoffN.succ (n : Nat) (s : MachineState) (h : HandoffN kr kf AR Q n s) :
    HandoffN kr kf AR Q (n + 1) s := by
  induction n generalizing s with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | ⟨a, hh, hr, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, hh, hr, hc.bind fun r hr => .done _ (ih r hr)⟩

/-- A reserve entry whose block arm goes on to `HandoffN … n` is one level more. -/
theorem ReserveAtK.toHandoff {ra n : Nat} {K : MachineState → Prop} {s : MachineState}
    (hAR : ∀ s, s.pc = Host.addrOf kr → retOf s.data = Host.addrOf ra → reg s.data .rdx = 24#64 → AR s)
    (hs : ReserveAtK kr kf ra K s)
    (hK : ∀ r, K r → Eventually (step1 Host.exe) (HandoffN kr kf AR Q n) r) :
    HandoffN kr kf AR Q (n + 1) s := by
  obtain ⟨h1, h2, h3, h, hr, hc⟩ := hs
  exact Or.inr ⟨hAR s h1 h2 h3, h, hr, hc.bind hK⟩

/-- **A callee's contract with its stops told apart**, entered at `entry` from a state meeting `P`:
it returns as `Q` says, or the run is at its reserve entry (`ReserveAtK`, the block arm ending in the
return), or at `W`. -/
def CalleeStop (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) (kr kf ra : Nat)
    (W : MachineState → Prop) (entry : Int64) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st => RetOf Q m st ∨ ReserveAtK kr kf ra (RetOf Q m) st ∨ W st) ⟨m, entry⟩

end

end ProverAsm.Runtime.X64.ReserveStop

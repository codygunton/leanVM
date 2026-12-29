module

public import ProverAsm.Runtime.X64.ReserveStop.Reserve

/-!
# The caller's stop shape, for the callers of `do_reserve_and_handle`

`reserve_stop` (Reserve.lean) says where the reserve goes from its entry. A caller that makes the
reserve call needs the same arms, with its own continuation `K` after the reserve's return: the
block arm does not end at the reserve's return but goes on to the caller's normal return.

`ReserveCases kr kf h K s`: at the entry `s` of the reserve (placed at `kr`, its
`finish_grow` at `kf`), by the inputs `len + additional` and `n`:

1. `2^64 ≤ len + additional`: cut `kr + 28`, then `handle_error` with RDI `0`;
2. `n ≥ 2^63`: the entry of `finish_grow` (RCX `n`, return `kr + 19`), then `handle_error` with RDI `0`;
3. `n < 2^63`: that entry, then the allocator's entry and its return, and at it RAX `0` and
   `handle_error` with RDI `1`, or RAX not `0` and `K` (reached from the reserve's return).

`reserve_cases` gives it from `reserve_stop`, given that the reserve's return reaches `K`.
`ReserveCases.bind` changes `K` to what each of its states goes on to.
-/

namespace ProverAsm.Runtime.X64.ReserveStop

open NativeRustcX64 ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

public section

@[expose] public section

/-- `r` is the return of the allocator call entered at `e`: RAX null and `handle_error` with RDI `1`,
or RAX not null and `K`. -/
def ResReturnedK [Host] (K : MachineState → Prop) (e r : MachineState) : Prop :=
  r.pc = retOf e.data ∧ rspOf r.data = rspOf e.data + 8#64 ∧
    ((reg r.data .rax = 0#64 ∧ Eventually (step1 Host.exe) (StopAt 1#64) r) ∨
     (reg r.data .rax ≠ 0#64 ∧ Eventually (step1 Host.exe) K r))

/-- **The refusal path**, from the entry `st1` of `finish_grow`, the block arm ending in `K`. -/
def RefusalK [Host] (kf : Nat) (K : MachineState → Prop) (st1 : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun e => AllocEntered kf st1.data e ∧
    Eventually (step1 Host.exe) (ResReturnedK K e) e) st1

/-- **The arms of the reserve** at its entry `s`, the reserve's return continuing to `K`. -/
def ReserveCases [Host] (kr kf : Nat) (h : VecHdr)
    (K : MachineState → Prop) (s : MachineState) : Prop :=
  (2 ^ 64 ≤ (reg s.data .rsi).toNat + (reg s.data .rdx).toNat →
    Eventually (step1 Host.exe) (fun t => t.pc = Host.addrOf (kr + 28) ∧
      Eventually (step1 Host.exe) (StopAt 0#64) t) s) ∧
  ((reg s.data .rsi).toNat + (reg s.data .rdx).toNat < 2 ^ 64 →
    2 ^ 63 ≤ newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat →
    Eventually (step1 Host.exe) (fun t =>
      AtFg kr kf (newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat) t ∧
        Eventually (step1 Host.exe) (StopAt 0#64) t) s) ∧
  ((reg s.data .rsi).toNat + (reg s.data .rdx).toNat < 2 ^ 64 →
    newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat < 2 ^ 63 →
    Eventually (step1 Host.exe) (fun t =>
      AtFg kr kf (newCapOf (reg s.data .rsi).toNat h.cap.toNat (reg s.data .rdx).toNat) t ∧
        RefusalK kf K t) s)

end

section
variable [Host] {kr kf : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : VecHdr}

/-- The block arm of `Refusal` goes on from the reserve's return to `K`. -/
theorem Refusal.toK {m0 : MachineData} {st1 : MachineState} {K : MachineState → Prop}
    (hK : ∀ r, ResReturn rt S σ0 h m0 r → Eventually (step1 Host.exe) K r)
    (hR : Refusal kf rt S σ0 h m0 st1) : RefusalK kf K st1 :=
  hR.mono fun _ ⟨hent, hret⟩ => ⟨hent, hret.mono fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3.imp id fun ⟨h0, hE⟩ => ⟨h0, hE.bind hK⟩⟩⟩

/-- **The arms of the reserve at its entry**, from `reserve_stop`, given that the reserve's return
reaches `K`. -/
theorem reserve_cases (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S)
    {s : MachineState} (hpc : s.pc = Host.addrOf kr)
    (hpre : ReservePreFor 1 1 false rt S σ0 h s.data) {K : MachineState → Prop}
    (hK : ∀ r, ResReturn rt S σ0 h s.data r → Eventually (step1 Host.exe) K r) :
    ReserveCases kr kf h K s := by
  obtain ⟨a, b, c⟩ := reserve_stop hp hpf hmal hre hS hpre
  exact ⟨fun hb => eventually_at hpc (a hb), fun hb hn => eventually_at hpc (b hb hn),
    fun hb hn => eventually_at hpc ((c hb hn).mono fun _ ⟨h1, h2⟩ => ⟨h1, h2.toK hK⟩)⟩

end

section
variable [Host] {kr kf : Nat} {h : VecHdr} {K K' : MachineState → Prop}

/-- `RefusalK` with a longer continuation. -/
theorem RefusalK.bind {st1 : MachineState} (hK : ∀ r, K r → Eventually (step1 Host.exe) K' r)
    (hR : RefusalK kf K st1) : RefusalK kf K' st1 :=
  hR.mono fun _ ⟨hent, hret⟩ => ⟨hent, hret.mono fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, h3.imp id fun ⟨h0, hE⟩ => ⟨h0, hE.bind hK⟩⟩⟩

/-- **The cases of the reserve with a longer continuation**: every state of `K` goes on to `K'`. -/
theorem ReserveCases.bind {s : MachineState} (hK : ∀ r, K r → Eventually (step1 Host.exe) K' r)
    (hc : ReserveCases kr kf h K s) : ReserveCases kr kf h K' s :=
  ⟨hc.1, hc.2.1, fun hb hn => (hc.2.2 hb hn).mono fun _ ⟨h1, h2⟩ => ⟨h1, h2.bind hK⟩⟩

end

end

end ProverAsm.Runtime.X64.ReserveStop

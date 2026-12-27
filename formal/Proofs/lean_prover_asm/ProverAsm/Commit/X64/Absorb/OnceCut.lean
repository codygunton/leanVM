module

public import ProverAsm.Commit.X64.Absorb.OnceIn
public import ProverAsm.Commit.X64.Absorb.AX

/-!
# `absorb`'s claim cut after `Once::call`

`Once::call` is the last step of a segment of the pool's machine. So the run from `c8` has two parts, each step the
program's own instruction (`step1In`) but that call:

- `claim_segIn`: from `c8` to a stop, to the swap of the block's flag (`cX`) when the flags are there, or to the entry
  of `Once::call`, whose one step (`OnceCallIn`) ends in a stop or at the cut;
- `InitBack`: the cut, the machine in `OnceLock::initialize` right after the call returned: `initialize`'s contract
  holds of the state (`OnceBack`), with the runtime's new state in it, and from each return of `initialize` in its
  contract `absorb` is at `cO`;
- `init_tail`: from the cut, `initialize`'s last block and `absorb`'s checks, to `cX` or a stop. It calls nothing, so
  it asks nothing of the runtime's state.

`init_tail` starts from the state that the call returned. That the cut survives other calls' steps is not stated.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish

@[expose] public section

/-- **The cut after `Once::call`** in a call of `absorb` entered at `m0`, `initialize`'s code at `ki`: `initialize`,
entered at `mi` (`InitCall`) on no flags, is right after `Once::call`'s return (`OnceBack`), and `absorb` is at `cO`
after each return of `initialize` in its contract. -/
def InitBack [Host] (rt : Runtime) (S Sc : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop)
    (st : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) (k ki : Nat)
    (s : MachineState) : Prop :=
  ∃ n mi, InitCall σ0 m0 mi ∧ OnceInitPre rt (OnceInit.initStack Sc) σ0 n none mi ∧
    OnceInit.OnceBack ki rt Sc n σ0 mi s ∧
    ∀ s', RetOf (OnceInitPost rt (OnceInit.initStack Sc) σ0 n none) mi s' →
      ∃ g, AtF k m0 fsz σ0 S X cO (PO rt S σ0 m0 X Y st fp done first xs) g s' (rtRel σ0.own)

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- **From `c8` to the swap of the flag, or through one `Once::call` to the cut after it**: every step before that call
is one instruction within `Rd` and `Wr`, which hold `firstRd` and `firstWr`, and so is the call. The runtime's state at
the call is `σ0`, which `rt` allows. -/
theorem claim_segIn (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {ki kc Sc : Nat}
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc) (hb : rt.budget ≤ Sc)
    (hσ : rt.pre σ0) (hSc : OnceInit.initStack Sc + fsz ≤ S) (hRd : ∀ q, firstRd S m0 q → Rd q)
    (hWr : ∀ q, firstWr S m0 q → Wr q) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8 (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s0
      (rtRel σ0.own)) :
    Eventually (step1In Host.exe Rd Wr) (fun s => AtStop s ∨
      (∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups)
        st fp done first xs) g' s (rtRel σ0.own)) ∨
      OnceCallIn Host.exe rt Rd Wr s fun s' => AtStop s' ∨
        InitBack rt S Sc σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs k ki s') s0 := by
  have hS : fsz ≤ S := Nat.le_trans (Nat.le_add_left _ _) hSc
  have hL : LiftL S m0 (step1In Host.exe Rd Wr) := fun _ _ h ↦ step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (.inr (.inl hq))) (fun q hq ↦ hWr q (.inl hq)) h)
  refine (c8_callR hL hp h hS hSc hA).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨g, hA⟩ | ⟨n, hl, hpre, hc, hres⟩
  · exact .done _ (.inl hs)
  · exact (c13_stepR hL hp h hS hA).monoR fun _ h ↦ h.imp_right .inl
  -- `initialize`, to the call of `Once::call`
  obtain ⟨mi, pc⟩ := s
  subst hl
  obtain ⟨hW, hR⟩ := once_init_in (apre_rt h) hSc hc
  refine (OnceInit.once_init_to hpi hpre fun _ _ h ↦ step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (hR q hq)) (fun q hq ↦ hWr q (hW q hq)) h)).monoR fun s hs ↦ ?_
  rcases hs with ⟨hn, -⟩ | ⟨-, a, hl, hret⟩
  · exact (hn rfl).elim
  refine .inr (.inr (onceCallIn_mono (fun q hq ↦ hRd q (hR q hq)) (fun q hq ↦ hWr q (hW q hq)) (fun s' hs' ↦ ?_)
    (OnceInit.once_call_in (Once.closure_specIn hpc hb) hσ hpre a hl)))
  exact hs'.symm.imp_right fun hs' ↦ ⟨n, mi, hc, hpre, .of_ret hpre a hret hs', hres⟩

/-- **From the cut after `Once::call` to the swap of the flag**, or a panic, under any step relation that takes the
steps within `firstRd` and `firstWr`. -/
theorem init_tail {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (firstRd S m0) (firstWr S m0) Host.exe s P → tr s P)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {ki Sc : Nat}
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hSc : OnceInit.initStack Sc + fsz ≤ S) {s : MachineState}
    (hs : InitBack rt S Sc σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs k ki s) :
    Eventually tr (fun s => AtStop s ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups)
        st fp done first xs) g' s (rtRel σ0.own)) s := by
  obtain ⟨n, mi, hc, hpre, hbk, hres⟩ := hs
  obtain ⟨hW, hR⟩ := once_init_in (apre_rt h) hSc hc
  refine (OnceInit.once_back_step hpi (fun s P h ↦ hlift s P (Kraken.Effects.AllAcc.mono hR hW h)) hpre hbk).bindR
    fun s' hs' ↦ ?_
  obtain ⟨g, hA⟩ := hres s' hs'
  exact claim_tailR
    (fun s P h ↦ hlift s P (Kraken.Effects.AllAcc.mono (fun q hq ↦ .inr (.inl hq)) (fun q hq ↦ .inl hq) h)) hp h
    (Nat.le_trans (Nat.le_add_left _ _) hSc) (.inl hA)

/-- **The runtime at the cut after `Once::call`**, in the memory there: a state `σ'` that the call returned, which
keeps the blocks and the threads of `σ0`, owns only what `σ0` owned or what was not data memory at `absorb`'s entry,
and has one more live block, the builder's flags: `n` clear bytes at `f`, which the builder's `OnceLock` holds. A byte
that is not data memory now was not at `absorb`'s entry, or was the runtime's. -/
theorem InitBack.runtime {Sc ki : Nat} {X Y : BitVec 64 → Prop} {s : MachineState}
    (hs : InitBack rt S Sc σ0 m0 X Y st fp done first xs k ki s) :
    ∃ σ' f n, RtAt rt σ' s.data.dmem ∧ KeepsLive σ0 σ' ∧ SameThreads σ0 σ' ∧
      (∀ q, σ'.own q → σ0.own q ∨ Unm m0 q) ∧ (∀ q, (s.data.dmem.get? q).isNone → σ0.own q ∨ Unm m0 q) ∧
      OnceLockAt s.data.dmem (off (reg m0 .rdi) 288) (some (f, n)) ∧ (f, n) ∈ σ'.live ∧ (f, n) ∉ σ0.live ∧
      ∀ i < n, s.data.dmem.get? (f + BitVec.ofNat 64 i) = some 0 ∧ ¬ σ'.own (f + BitVec.ofNat 64 i) := by
  obtain ⟨n, mi, hc, -, ⟨-, -, σ', ⟨f, n'⟩, hpost, hno, hkl, -, hol, hfresh, -⟩, -⟩ := hs
  obtain ⟨rfl, hclear, hfr⟩ := hfresh rfl
  rw [hc.rdi] at hol
  refine ⟨σ', f, n', hpost.rtAt, hkl, hpost.threads, fun q hq ↦ ?_, fun q hq ↦ ?_, hol, hfr.2.1, hfr.2.2,
    fun i hi ↦ ⟨hclear i hi, (hfr.1.2.2 i hi).2.1⟩⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact own_or_unm hc.kept h
    · exact absurd hq (hno q h)
  · exact own_or_unm (hc.kept.step hpost.keepOff fun _ h ↦ .inl h) hq

end

end

#guard_axioms claim_segIn
#guard_axioms init_tail
#guard_axioms InitBack.runtime

end ProverAsm.Commit.X64.Absorb

module

public import ProverAsm.Commit.X64.Merkle.EdgeE
public import ProverAsm.Commit.X64.Merkle.EdgeA
public import ProverAsm.Commit.X64.Merkle.EdgeK
public import ProverAsm.Commit.X64.Merkle.EdgeMB
public import ProverAsm.Commit.X64.Merkle.EdgeB
public import ProverAsm.Commit.X64.Merkle.EdgeL
public import ProverAsm.Commit.X64.Merkle.EdgeC2
public import ProverAsm.Commit.X64.Merkle.EdgeC1
public import ProverAsm.Heavy

/-!
# `MerkleBuilder::new`'s contract

`new_spec`: on a host that places the pinned code at `k`, with `new`'s label there, `new` meets `NewSpec`,
given the callees' contracts (`malloc`, `calloc` with the direction flag, `keccak_f`) and a stack of the frame
and the callees'. The run goes through the cuts by `Cfg.spec2`, each step one edge module's.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Commit.MerkleBuilderNew

public section

theorem Rooms.shift [Host] {R : Nat → Runtime} {F : Prop} {S : Nat} (h : Rooms R F S) (a : Nat) :
    Rooms (fun q => R (q + a)) F S :=
  ⟨fun hab => h.weak (Nat.add_le_add_right hab a),
    fun n b hn => by rw [Nat.add_assoc]; exact h.malloc n (b + a) hn,
    fun n b hn => by rw [Nat.add_assoc]; exact h.calloc n (b + a) hn⟩

/-- Another form of a cut's fact. -/
theorem at2_same [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel)
    (hP : P g st.data → P' g st.data) : At2 k m0 fsz Out H c P' g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP hA.p⟩

/-- **`MerkleBuilder::new` meets its contract with its exact stops**, from a heap with `newRoom nl` bytes of room more
than at its end. -/
theorem new_specAt [Host] {k : Nat} (hp : Placed code k) (hent : Kraken.label! newLabel = Host.addrOf k)
    {R : Nat → Runtime} {F : Prop} {S Srt lanes nl : Nat} (hS : 608 + Sc Srt ≤ S) (hR : Rooms R F Srt)
    (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) (a : Nat) :
    NewSpecAt (R (newRoom nl + a)) (R a) F S lanes nl := by
  intro σ0 rw' dw lw m0 hpre
  rw [hent]
  have hR' := Rooms.shift hR a
  have hpre' : ∀ j g, NewPre (R (left nl j g + a)) S σ0 nl rw' dw lw m0 := fun j g =>
    hpre.weak (hR.weak (Nat.add_le_add_right (left_le nl j g) a))
  have next : ∀ {j g d st'}, Next k (fun q => R (q + a)) F S Srt lanes σ0 m0 nl rw' dw lw j g d st' →
      Done (R (0 + a)) F S lanes nl rw' dw lw σ0 m0 st' ∨ ∃ j' g', At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) (node j')
        (fun g d => fact (R (left nl j' g + a)) F σ0 m0 nl rw' dw lw j' g d) g' st' (rtRel σ0.own) ∧
        μ j' g' st'.data < μ j g d :=
    fun h => h.imp_right fun ⟨j', g', hA, hlt⟩ => ⟨j', g', at2_same hA fun hp => hp, hlt⟩
  have run := Cfg.spec2 (k := k) node (fun _ => Hp Srt σ0 m0)
    (fun j g d => fact (R (left nl j g + a)) F σ0 m0 nl rw' dw lw j g d) μ
    (Q := Done (R (0 + a)) F S lanes nl rw' dw lw σ0 m0) (fun j g st h => ?_) (j := 0) (rel := rtRel σ0.own)
      (entry_at (k := k) hpre hS).toRel
  · refine run.mono fun st h => ?_
    rw [Nat.zero_add] at h
    exact h
  have h : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) (node j) (fact (R (left nl j g + a)) F σ0 m0 nl rw' dw lw j) g st
      (rtRel σ0.own) := at2_same h fun hp => hp
  have hq := hpre' j g
  match j, h, hq with
  | 0, h, hq => exact (step0 (R := fun q => R (q + a)) hp hq hS hR' h).mono fun _ => next
  | 1, h, hq => exact (step1 (R := fun q => R (q + a)) hp hq hS hkf h).mono fun _ => next
  | 2, h, hq => exact (stepK (R := fun q => R (q + a)) hp hq hS hkf h).mono fun _ => next
  | 3, h, hq => exact (stepM (R := fun q => R (q + a)) hp hq hS hR' h).mono fun _ => next
  | 4, h, hq => exact (stepB (R := fun q => R (q + a)) hp hq hS hR' h).mono fun _ => next
  | 5, h, hq => exact (stepL (R := fun q => R (q + a)) hp hq hS hR' h).mono fun _ => next
  | 6, h, hq => exact (stepC2 (R := fun q => R (q + a)) hp hq hS hR' h).mono fun _ => next
  | _ + 7, h, hq => exact (stepC1 hp hq hS h).mono fun _ h => .inl h

/-- **The first call of `keccak_f`**: with a zero block before the data, the run reaches it (`KeccakAt`) or stops, from the allocator's contracts alone. -/
theorem new_keccak [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Srt nl rw dw lw : Nat} {σ0 : RtState} {m0 : MachineData}
    (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) (hmal : MallocSpec rt Srt) (hcal : CallocSpec rt Srt) (hz : 0 < zbOf dw lw) :
    Eventually (_root_.step1 Host.exe) (fun st => KeccakAt k st ∨ AtStop st) ⟨m0, Host.addrOf k⟩ :=
  (step0_cA (R := fun _ => rt) (F := True) hp hpre hS (Rooms.const hmal hcal) (entry_at (k := k) hpre hS).toRel).bind fun _ h =>
    h.elim (fun h => .done _ (.inr h.1)) fun ⟨_, h⟩ => (step1_call (R := fun _ => rt) (lanes := 4) hp hpre hS h).mono fun _ h =>
      h.elim (fun h => .inr h.1) fun h => h.elim (fun h => absurd h.1 (by omega)) fun h => .inl h.1

/-- **`MerkleBuilder::new` meets its contract.** -/
theorem new_specT [Host] {k : Nat} (hp : Placed code k) (hent : Kraken.label! newLabel = Host.addrOf k)
    {rt : Runtime} {S Srt lanes : Nat} (hS : 608 + Sc Srt ≤ S) (hmal : MallocSpec rt Srt)
    (hcal : CallocSpec rt Srt) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) (nl : Nat) :
    NewSpecAt rt rt True S lanes nl :=
  new_specAt hp hent hS (Rooms.const hmal hcal) hkf 0

theorem new_spec [Host] {k : Nat} (hp : Placed code k) (hent : Kraken.label! newLabel = Host.addrOf k)
    {rt : Runtime} {S Srt lanes : Nat} (hS : 608 + Sc Srt ≤ S) (hmal : MallocSpec rt Srt)
    (hcal : CallocSpec rt Srt) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) : NewSpec rt S lanes :=
  NewSpecAt.spec (new_specT hp hent hS hmal hcal hkf)

end

#guard_axioms new_specAt
#guard_axioms new_spec
#guard_axioms new_keccak

end ProverAsm.Commit.X64.Merkle

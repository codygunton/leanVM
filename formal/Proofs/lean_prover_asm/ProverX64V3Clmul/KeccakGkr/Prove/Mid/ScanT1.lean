module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanSteps1B
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanEnds
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanT0

/-!
# `Witness::prove`'s scan of table `1` (`block_weights`): the loops (x86-64)

`T1`: from table `1`'s first slot (`c457`) the scan reaches `Exit1`: a stop, table `0`'s groups
(`c616`), table `1`'s groups (`c684`) or the groups built (`c702`). Each loop ends by an induction,
as `T0`'s: the inner loops on the steps left in the slot (`32 - tOf`), the slots' loops on the
slots left (`nSlots - sOf`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Host] {k : Nat} {c : Call} {s0 : MachineState} {E Stp : MachineState → Prop}

/-- **Phase `b`'s inner loop of table `1`** (`c523`): `Exit1`, or the next slot (`c507`). -/
theorem I523 (F : ScanEnds k s0 E Stp) (hp : Placed WitnessProve.code k) (he : Entry c) (hre : ReallocSpec c.rt c.S)
    (m : Nat) : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st → 32 - tOf g ≤ m →
      At2 k c.m0 2008 (Out c) NoH c523 (P523 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (PushExit1 Stp c k g) st := by
  induction m with
  | zero =>
    intro g st r0 hm hA
    have := hA.p.inner.tOf_lt
    omega
  | succ m ih =>
    intro g st r0 hm hA
    have htl := hA.p.inner.tOf_lt
    refine (eventually_reaches (c523_step (Stp := Stp) hp he hre hA)).bind fun st1 ⟨h, r1⟩ ↦ ?_
    rcases h with h | h | ⟨g1, hB, hs, ht⟩ | ⟨g1, hB, hs⟩ | ⟨g1, hB, hs, ha⟩
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)
    · exact (ih (r0.trans r1) (by omega) hB).mono fun _ h ↦
        h.imp_right fun ⟨g2, h2, hs2⟩ ↦ ⟨g2, h2, by rw [hs2, hs]⟩
    · exact (c584_step hp he hB).mono fun _ h ↦
        h.imp_right fun ⟨g2, h2, hs2⟩ ↦ ⟨g2, h2, by rw [hs2, hs]⟩
    · refine (eventually_reaches (c564_step hp he hB)).bind fun st2 ⟨h, r2⟩ ↦ ?_
      rcases h with ⟨h0, hf⟩ | ⟨g2, hC, hs2⟩
      · exact .done _ (.inl (.inl (F.realloc (.inr hB.pc) (by rw [← h0]; exact ha.pre r0) r2 hf)))
      · exact (c584_step hp he hC).mono fun _ h ↦
          h.imp_right fun ⟨g3, h3, hs3⟩ ↦ ⟨g3, h3, by rw [hs3, hs2, hs]⟩

/-- **Phase `b`'s slots of table `1`** (`c507`), the slots left at most `n`: `Exit1`. -/
theorem L507 (F : ScanEnds k s0 E Stp) (hp : Placed WitnessProve.code k) (he : Entry c) (hre : ReallocSpec c.rt c.S)
    (n : Nat) : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st → nSlots c 1 - sOf g ≤ n →
      At2 k c.m0 2008 (Out c) NoH c507 (P507 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (Exit1 Stp c k) st := by
  induction n with
  | zero =>
    intro g st r0 hn hA
    have := hA.p.lt
    omega
  | succ n ih =>
    intro g st r0 hn hA
    have hlt := hA.p.lt
    refine (eventually_reaches (c507_step hp he hA)).bind fun st1 ⟨⟨g1, hB, hs, _⟩, r1⟩ ↦ ?_
    refine (eventually_reaches (I523 F hp he hre 32 (r0.trans r1) (by omega) hB)).bind fun st2 ⟨h, r2⟩ ↦ ?_
    rcases h with h | ⟨g2, hC, hs2⟩
    · exact .done _ h
    · exact ih ((r0.trans r1).trans r2) (by omega) hC

/-- **Phase `a`'s inner loop of table `1`** (`c466`): `Exit1`, or the next slot (`c457`). -/
theorem I466 (F : ScanEnds k s0 E Stp) (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hre : ReallocSpec c.rt c.S) (m : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st → 32 - tOf g ≤ m →
      At2 k c.m0 2008 (Out c) NoH c466 (P466 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (fun st' ↦ Exit1 Stp c k st' ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) st := by
  induction m with
  | zero =>
    intro g st r0 hm hA
    have := hA.p.inner.tOf_lt
    omega
  | succ m ih =>
    intro g st r0 hm hA
    have htl := hA.p.inner.tOf_lt
    refine (eventually_reaches (c466_step (Stp := Stp) hp he hmal hA)).bind fun st1 ⟨h, r1⟩ ↦ ?_
    rcases h with h | ⟨g1, hB, ha⟩ | h | ⟨g1, hB, hs, ht⟩
    · exact .done _ (.inl h)
    · refine (eventually_reaches (c489_step hp he hB)).bind fun st2 ⟨h, r2⟩ ↦ ?_
      rcases h with ⟨h0, hf⟩ | ⟨g2, hC, -⟩
      · exact .done _ (.inl (.inl (F.malloc (.inr hB.pc) (by rw [← h0]; exact ha.pre r0) r2 hf)))
      refine (eventually_reaches (c491_step (Stp := Stp) hp he hC)).bind fun st3 ⟨h, r3⟩ ↦ ?_
      rcases h with h | ⟨g3, hD, -⟩
      · exact .done _ (.inl h)
      · exact (L507 F hp he hre _ (((r0.trans r1).trans r2).trans r3) le_rfl hD).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
    · exact (ih (r0.trans r1) (by omega) hB).mono fun _ h ↦
        h.imp_right fun ⟨g2, h2, hs2⟩ ↦ ⟨g2, h2, by rw [hs2, hs]⟩

/-- **Phase `a`'s slots of table `1`** (`c457`), the slots left at most `n`: `Exit1`. -/
theorem L457 (F : ScanEnds k s0 E Stp) (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hre : ReallocSpec c.rt c.S) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st → nSlots c 1 - sOf g ≤ n →
      At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (Exit1 Stp c k) st := by
  induction n with
  | zero =>
    intro g st r0 hn hA
    have := hA.p.lt
    omega
  | succ n ih =>
    intro g st r0 hn hA
    have hlt := hA.p.lt
    refine (eventually_reaches (c457_step hp he hA)).bind fun st1 ⟨⟨g1, hB, h64, _⟩, r1⟩ ↦ ?_
    have hs : sOf g1 = sOf g := by simp only [sOf, h64]
    refine (eventually_reaches (I466 F hp he hmal hre 32 (r0.trans r1) (by omega) hB)).bind fun st2 ⟨h, r2⟩ ↦ ?_
    rcases h with h | ⟨g2, hC, hs2⟩
    · exact .done _ h
    · exact ih ((r0.trans r1).trans r2) (by omega) hC

/-- **Table `1`'s scan** from its first slot (`c457`): a stop, table `0`'s groups (`c616`), table
`1`'s groups (`c684`) or the groups built (`c702`). -/
theorem T1 (F : ScanEnds k s0 E Stp) (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hre : ReallocSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState} (r0 : Reaches s0 st)
    (hA : At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Exit1 Stp c k) st :=
  L457 F hp he hmal hre _ r0 le_rfl hA

end

end ProverX64V3Clmul.KeccakGkr.Prove

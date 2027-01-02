module

public import ProverAsm.Commit.X64.Merkle.EdgeE
public import ProverAsm.Commit.X64.Merkle.EdgeA
public import ProverAsm.Commit.X64.Merkle.EdgeK
public import ProverAsm.Commit.X64.Merkle.EdgeMB
public import ProverAsm.Commit.X64.Merkle.EdgeB
public import ProverAsm.Commit.X64.Merkle.EdgeL
public import ProverAsm.Commit.X64.Merkle.EdgeC2
public import ProverAsm.Commit.X64.Merkle.EdgeC1
public import ProverAsm.Runtime.X64.Reach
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

theorem RoomsVia.shift [Host] {R : Nat → Runtime} {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {S : Nat}
    (h : RoomsVia R G Stp S) (a : Nat) : RoomsVia (fun q => R (q + a)) G Stp S :=
  ⟨fun hab => h.weak (Nat.add_le_add_right hab a),
    fun n b hn => by rw [Nat.add_assoc]; exact h.malloc n (b + a) hn,
    fun n b hn => by rw [Nat.add_assoc]; exact h.calloc n (b + a) hn⟩

/-- The cuts at the returns of `new`'s allocations: the nodes, the counters' outer box, a level's counters, the top level's. -/
@[expose] def nullCuts : List Nat := [1, 4, 6, 7]

/-- **Why `new` stops, with the call that failed**: an assertion that the arguments do not meet; `handle_error` after a null
answer, with its reason `G` at the call's return; or a stop `Stp` of the calls. -/
@[expose] def NewStopVia [Host] (k : Nat) (G : Label → MachineState → Prop) (Stp : MachineState → Prop) (nl rw dw lw : Nat)
    (st : MachineState) : Prop :=
  (AtStop st ∧ ¬ NewArgs nl rw dw lw) ∨
    (∃ j ∈ nullCuts, ∃ r, r.pc = Host.addrOf (k + (node j).i) ∧ G (allocOf j) r ∧ Reaches r st ∧ FailStop st) ∨ Stp st

/-- The return, or a stop with its reason. -/
@[expose] def DoneVia [Host] (k : Nat) (rt : Runtime) (G : Label → MachineState → Prop) (Stp : MachineState → Prop) (S lanes nl rw dw lw : Nat)
    (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NewPostAligned rt S σ0 lanes nl rw dw lw m0 st.data) ∨ NewStopVia k G Stp nl rw dw lw st

/-- **`MerkleBuilder::new` meets its contract with the reasons of its stops**, from a heap with `newRoom nl` bytes of room more
than at its end. -/
theorem new_specVia [Host] {k : Nat} (hp : Placed code k) (hent : Kraken.label! newLabel = Host.addrOf k)
    {R : Nat → Runtime} {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {S Srt lanes nl : Nat} (hS : 608 + Sc Srt ≤ S)
    (hR : RoomsVia R G Stp Srt) (hG : ∀ l st, G l st → Host.refuses) (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) (a : Nat) (σ0 : RtState) (rw' dw lw : Nat) :
    SpecVia (NewStopVia k G Stp nl rw' dw lw) (Kraken.label! newLabel) (NewPre (R (newRoom nl + a)) S σ0 nl rw' dw lw)
      (NewPostAligned (R a) S σ0 lanes nl rw' dw lw) := by
  intro m0 hpre
  rw [hent]
  have hR' := RoomsVia.shift hR a
  have hpre' : ∀ j g, NewPre (R (left nl j g + a)) S σ0 nl rw' dw lw m0 := fun j g =>
    hpre.weak (hR.weak (Nat.add_le_add_right (left_le nl j g) a))
  -- a step's end, with the reason `F` of its own null block
  have next : ∀ {F : Prop} {j g st st'}, (F → FailStop st' → Reaches st st' → ∃ j ∈ nullCuts, ∃ r, r.pc = Host.addrOf (k + (node j).i) ∧
      G (allocOf j) r ∧ Reaches r st' ∧ FailStop st') →
      (Next k (fun q => R (q + a)) F G S Srt lanes σ0 m0 nl rw' dw lw j g st.data st' ∨ Stp st') ∧ Reaches st st' →
      DoneVia k (R (0 + a)) G Stp S lanes nl rw' dw lw σ0 m0 st' ∨ ∃ j' g', At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) (node j')
        (fun g d => fact (R (left nl j' g + a)) (NullAt G k j' d) σ0 m0 nl rw' dw lw j' g d) g' st' (rtRel σ0.own) ∧
        μ j' g' st'.data < μ j g st.data := fun hF ⟨h, hr⟩ => by
    rcases h with (h | ⟨j', g', hA, hlt⟩) | h
    · rcases h with h | ⟨hs, hN⟩
      · exact .inl (.inl h)
      · exact .inl (.inr (hN.elim (fun ⟨f, hf⟩ => .inr (.inl (hF f hf hr))) fun h => .inl ⟨hs, h⟩))
    · exact .inr ⟨j', g', at2_same hA fun hp => hp, hlt⟩
    · exact .inl (.inr (.inr (.inr h)))
  have run := Cfg.spec2 (k := k) node (fun _ => Hp Srt σ0 m0)
    (fun j g d => fact (R (left nl j g + a)) (NullAt G k j d) σ0 m0 nl rw' dw lw j g d) μ
    (Q := DoneVia k (R (0 + a)) G Stp S lanes nl rw' dw lw σ0 m0) (fun j g st h => ?_) (j := 0) (rel := rtRel σ0.own)
      (entry_at (k := k) hpre hS).toRel
  · refine run.mono fun st h => ?_
    rw [Nat.zero_add] at h
    exact h
  have hs : ∀ {F : Prop} {st' : MachineState}, (F → False) → F → FailStop st' → Reaches st st' → ∃ j ∈ nullCuts, ∃ r,
      r.pc = Host.addrOf (k + (node j).i) ∧ G (allocOf j) r ∧ Reaches r st' ∧ FailStop st' := fun hn hF => (hn hF).elim
  have hc : ∀ i ∈ nullCuts, st.pc = Host.addrOf (k + (node i).i) → ∀ {st' : MachineState}, NullAt G k i st.data → FailStop st' → Reaches st st' →
      ∃ j ∈ nullCuts, ∃ r, r.pc = Host.addrOf (k + (node j).i) ∧ G (allocOf j) r ∧ Reaches r st' ∧ FailStop st' :=
    fun i hi hpc st' hG hf hr => ⟨i, hi, st, hpc, by unfold NullAt at hG; rwa [← hpc] at hG, hr, hf⟩
  have hq := hpre' j g
  have : Fact (False → Host.refuses) := ⟨False.elim⟩
  have cause : ∀ i, Fact (NullAt G k i st.data → Host.refuses) := fun i => ⟨fun h => hG _ _ h⟩
  match j, h, hq with
  | 0, h, hq =>
    exact (eventually_reaches (step0 (R := fun q => R (q + a)) (F := False) hp hq hS hR' (at2_same h fun h => h))).mono fun _ => next (hs id)
  | 1, h, hq =>
    exact (eventually_reaches ((step1 (R := fun q => R (q + a)) (F := NullAt G k 1 st.data) hp hq hS hkf (at2_same h fun h => h)).mono fun _ => .inl)).mono fun _ => next (hc 1 (by decide) h.pc)
  | 2, h, hq =>
    exact (eventually_reaches ((stepK (R := fun q => R (q + a)) (F := False) hp hq hS hkf (at2_same h fun h => h)).mono fun _ => .inl)).mono fun _ => next (hs id)
  | 3, h, hq =>
    exact (eventually_reaches (stepM (R := fun q => R (q + a)) (F := False) hp hq hS hR' (at2_same h fun h => h))).mono fun _ => next (hs id)
  | 4, h, hq =>
    exact (eventually_reaches (stepB (R := fun q => R (q + a)) (F := NullAt G k 4 st.data) hp hq hS hR' (at2_same h fun h => h))).mono fun _ => next (hc 4 (by decide) h.pc)
  | 5, h, hq =>
    exact (eventually_reaches (stepL (R := fun q => R (q + a)) (F := False) hp hq hS hR' (at2_same h fun h => h))).mono fun _ => next (hs id)
  | 6, h, hq =>
    exact (eventually_reaches (stepC2 (R := fun q => R (q + a)) (F := NullAt G k 6 st.data) hp hq hS hR' (at2_same h fun h => h))).mono fun _ => next (hc 6 (by decide) h.pc)
  | n + 7, h, hq =>
    exact (eventually_reaches ((stepC1 (F := NullAt G k 7 st.data) hp hq hS (at2_same h fun h => h)).mono fun _ h => .inl (.inl h))).mono fun _ => next (hc 7 (by decide) h.pc)

/-- **`MerkleBuilder::new` meets its contract with its exact stops**, from a heap with `newRoom nl` bytes of room more
than at its end. -/
theorem new_specAt [Host] {k : Nat} (hp : Placed code k) (hent : Kraken.label! newLabel = Host.addrOf k)
    {R : Nat → Runtime} {F : Prop} {S Srt lanes nl : Nat} (hS : 608 + Sc Srt ≤ S) (hR : Rooms R F Srt)
    (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) (a : Nat) :
    NewSpecAt (R (newRoom nl + a)) (R a) F S lanes nl := fun σ0 rw' dw lw m0 hpre =>
  (new_specVia (Stp := fun _ => False) hp hent hS hR.cause.via (fun _ _ h => h.2) hkf a σ0 rw' dw lw m0 hpre).mono fun _ h => h.imp_right fun h =>
    h.elim (fun h => ⟨h.1, .inr h.2⟩) fun h => h.elim (fun ⟨_, _, _, _, hF, _, hs⟩ => ⟨hs.atStop, .inl ⟨hF.1, hs⟩⟩) False.elim

/-- **The first call of `keccak_f`**: with a zero block before the data, the run reaches it (`KeccakAt`) or a failed allocation, or stops at an
assertion that the arguments do not meet, from the allocator's contracts alone. -/
theorem new_keccak [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Srt nl rw dw lw : Nat} {σ0 : RtState} {m0 : MachineData}
    (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) (hmal : MallocSpec rt Srt) (hcal : CallocSpec rt Srt) (hz : 0 < zbOf dw lw) :
    Eventually (NativeRustcX64.step1 Host.exe) (fun st => KeccakAt k st ∨ FailStop st ∨ (AtStop st ∧ ¬ NewArgs nl rw dw lw)) ⟨m0, Host.addrOf k⟩ :=
  (step0_cA (R := fun _ => rt) (F := True ∧ Host.refuses) (G := fun _ _ => True ∧ Host.refuses) (Stp := fun _ => False) hp hpre hS (Rooms.const hmal hcal).cause.via
    (entry_at (k := k) hpre hS).toRel).bind fun st' h =>
    have stop : ∀ {s}, AtStop s ∧ NewStop (True ∧ Host.refuses) nl rw dw lw s → KeccakAt k s ∨ FailStop s ∨ (AtStop s ∧ ¬ NewArgs nl rw dw lw) :=
      fun h => .inr (h.2.imp And.right fun hn => ⟨h.1, hn⟩)
    h.elim (fun h => h.elim (fun h => .done _ (stop h)) fun ⟨_, h⟩ =>
      have : Fact (NullAt (fun _ _ => True ∧ Host.refuses) k 1 st'.data → Host.refuses) := ⟨And.right⟩
      (step1_call (R := fun _ => rt) (G := fun _ _ => True ∧ Host.refuses) (lanes := 4) hp hpre hS h).mono fun _ h =>
        h.elim stop fun h => h.elim (fun h => absurd h.1 (by omega)) fun h => .inl h.1) False.elim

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

#guard_axioms new_specVia
#guard_axioms new_specAt
#guard_axioms new_spec
#guard_axioms new_keccak

end ProverAsm.Commit.X64.Merkle

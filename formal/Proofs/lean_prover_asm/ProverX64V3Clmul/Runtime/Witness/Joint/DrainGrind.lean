import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Commit.X64.CallMatrixTarget
import ProverAsm.Witness.AbortChain
import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Witness.TwoState
import ProverAsm.Heavy

/-!
# C2.08: `drain` between two claims of `grind`'s job, with two threads

**`drain_two`**: on `ColdLib.host2`, which has the pinned `drain`, `grind`'s closure and its `call_once` shim, all premises of `C208GrindFnCall` hold at two states of one call of `drain`, before its first claim (directive 35) and before a later one (71), with two threads. The `Pool` is the one of `TwoState.lean`, its counter at the number of the tasks that are taken, and `TOPOLOGY` has two threads. **`drain_two_runs`**: so that part says something there: `drain` calls the closure.

**What they do not show**: that a run comes to these states.
-/

namespace ProverAsm.Witness.DrainGrind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.LibcWitness.Two (End pE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.PlaceCells ProverAsm.Witness.TwoState
open ProverAsm.Witness.ColdLib ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Witness.Commit (Ent w storeAll holdsAt_storeAll get?_storeAll_out)
open ProverAsm.Witness.LayoutBuild (length_ws wordAt_ws)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Statement.TranscriptTier (grindJob grindClaimSym grindVtableLabel)
open ProverAsm.Runtime.DrainWalk

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

set_option maxRecDepth 100000

/-- The saved registers in `drain`'s frame, zeros. -/
def esD : List Ent := [(0x200FFFD8#64, 48, (List.replicate 6 0).flatMap w)]

theorem data_D : Data esD where
  len := by unfold esD; decide +kernel
  lay := by unfold esD; decide +kernel
  area := by unfold esD; decide +kernel

section
variable [End]

/-- The memory at `drain`'s entry. -/
abbrev dD : DataMem := dT slotOf (startOf cellsAt) esD

/-- The entry of `drain` on the pool. -/
def xD : MachineData where
  regs := { rsp := 0x20100008, rdi := UInt64.ofBitVec pE }
  dmem := dD
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The memory with the counter at `v`. -/
@[irreducible] def dV (v : Nat) : DataMem := storeAll dD [(pE + BitVec.ofNat 64 poolCounter, 8, [v].flatMap w)]

/-- `drain` between two claims, `v` tasks taken, `r` its guess of the next claim. -/
def uD (v r : Nat) (r13 : UInt64) (rbp : UInt64) : MachineData where
  regs := { rsp := 0x200FFFC0, rbx := UInt64.ofBitVec pE, r12 := 8, r14 := 0x20030000, r15 := 512, rcx := UInt64.ofNat (512 - v), rax := UInt64.ofNat r, r13 := r13, rbp := rbp }
  dmem := dV v
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The job. -/
abbrev jobD : Job := grindJob 0x20030000#64

theorem out_V {v : Nat} {q : BitVec 64} (h : ¬ (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000400)) : (dV v).get? q = dD.get? q := by
  unfold dV
  refine get?_storeAll_out q _ _ fun e he i hi hq ↦ h ?_
  obtain rfl := List.mem_singleton.1 he
  have hi : i < 8 := by
    rw [length_ws] at hi
    exact hi
  rw [← hq]
  exact (by decide : ∀ i < 8, 0x10000000 ≤ (pE + BitVec.ofNat 64 poolCounter + BitVec.ofNat 64 i).toNat ∧ (pE + BitVec.ofNat 64 poolCounter + BitVec.ofNat 64 i).toNat < 0x10000400) i hi

theorem hold_V (v : Nat) : HoldsAt (dV v) (pE + BitVec.ofNat 64 poolCounter) ([v].flatMap w) := by
  unfold dV
  exact holdsAt_storeAll [(pE + BitVec.ofNat 64 poolCounter, 8, [v].flatMap w)] _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, length_ws]; rfl)
    ⟨by simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide, by simp⟩ _ List.mem_cons_self

theorem some_V {v : Nat} {q : BitVec 64} (h : q.toNat < 0x40001000) : ((dV v).get? q).isSome := by
  by_cases hc : ∃ i < 8, pE + BitVec.ofNat 64 poolCounter + BitVec.ofNat 64 i = q
  · obtain ⟨i, hi, rfl⟩ := hc
    rw [hold_V v i (by rw [length_ws]; exact hi)]
    rfl
  · have : (dV v).get? q = dD.get? q := by
      unfold dV
      refine get?_storeAll_out q _ _ fun e he i hi hq ↦ hc ?_
      obtain rfl := List.mem_singleton.1 he
      rw [length_ws] at hi
      exact ⟨i, hi, hq⟩
    rw [this]
    exact dT_some data_D h

/-- **`drain`'s facts between two claims**, with two threads. -/
theorem at_D {v : Nat} (hv : v < 512) (r : Nat) (r13 rbp : UInt64) : Geo xD ∧ Frm xD (uD v r r13 rbp).dmem ∧ At xD jobD 2 v (uD v r r13 rbp) := by
  have hz : ∀ i < 6, ∀ j < 8, 0x20000000 ≤ (0x200FFFD8#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat := by decide
  have sv : ∀ i < 6, ∀ a : BitVec 64, a = 0x200FFFD8#64 + BitVec.ofNat 64 (8 * i) → WordAt (dV v) a 8 (0#64).toNat := fun i hi a ha ↦ by
    subst ha
    have h : WordAt dD (0x200FFFD8#64 + BitVec.ofNat 64 (8 * i)) 8 0 := wordAt_ws (dT_holds data_D _ List.mem_cons_self) i 0 (by rw [List.length_replicate]; exact hi) rfl (List.getElem_replicate ..) (by decide)
    exact h.of_agree fun j hj ↦ out_V (by have := hz i hi j hj; omega)
  refine ⟨⟨(by decide : 80 ≤ 0x20100008), (by decide : 0x20100008 + 8 ≤ 2 ^ 64), by show NoWrap pE poolBytes; unfold NoWrap; decide, by show Apart (0x20100008#64 - 80#64) 88 pE poolBytes; unfold Apart; decide⟩,
    ⟨fun i hi ↦ some_V ?_, fun i hi ↦ some_V ?_⟩, ⟨(by decide : 0x200FFFC0#64 = 0x20100008#64 - 72#64), rfl, rfl, rfl, rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ out_V ?_⟩⟩⟩
  · show ((0x20100008#64 - 80#64) + BitVec.ofNat 64 i).toNat < _
    rw [show 0x20100008#64 - 80#64 = BitVec.ofNat 64 0x200FFFB8 by decide, nat_add (by omega)]
    omega
  · have hp : pE.toNat + poolBytes < 0x10000400 := by decide
    show (pE + BitVec.ofNat 64 i).toNat < _
    have hi : i < poolBytes := hi
    rw [show pE = BitVec.ofNat 64 0x10000080 by decide, nat_add (by rw [show pE.toNat = 0x10000080 by decide] at hp; omega)]
    rw [show pE.toNat = 0x10000080 by decide] at hp
    omega
  · exact wordAt_ws (l := [v]) (hold_V v) 0 v (by exact Nat.zero_lt_one) (BitVec.add_zero _).symm rfl (by omega)
  · exact sv 0 (by decide) _ (by exact (by decide : 0x20100008#64 - 80#64 + BitVec.ofNat 64 32 = 0x200FFFD8#64 + BitVec.ofNat 64 (8 * 0)))
  · exact sv 1 (by decide) _ (by exact (by decide : 0x20100008#64 - 80#64 + BitVec.ofNat 64 40 = 0x200FFFD8#64 + BitVec.ofNat 64 (8 * 1)))
  · exact sv 2 (by decide) _ (by exact (by decide : 0x20100008#64 - 80#64 + BitVec.ofNat 64 48 = 0x200FFFD8#64 + BitVec.ofNat 64 (8 * 2)))
  · exact sv 3 (by decide) _ (by exact (by decide : 0x20100008#64 - 80#64 + BitVec.ofNat 64 56 = 0x200FFFD8#64 + BitVec.ofNat 64 (8 * 3)))
  · exact sv 4 (by decide) _ (by exact (by decide : 0x20100008#64 - 80#64 + BitVec.ofNat 64 64 = 0x200FFFD8#64 + BitVec.ofNat 64 (8 * 4)))
  · exact sv 5 (by decide) _ (by exact (by decide : 0x20100008#64 - 80#64 + BitVec.ofNat 64 72 = 0x200FFFD8#64 + BitVec.ofNat 64 (8 * 5)))
  · show ¬ (0x10000000 ≤ (0x20100008#64 + BitVec.ofNat 64 i).toNat ∧ (0x20100008#64 + BitVec.ofNat 64 i).toNat < 0x10000400)
    rw [show 0x20100008#64 = BitVec.ofNat 64 0x20100008 from rfl, nat_add (by omega)]
    omega

omit [End] in
/-- The closure's vtable. -/
theorem vtable_D : ∃ A, addrOf grindVtableLabel = BitVec.ofNat 64 A ∧ 0x1000000 ≤ A ∧ A < 0x5000000 :=
  ⟨_, hostFacts2.data _ (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem slot_D (v : Nat) : VtableSlotAt (dV v) (addrOf grindVtableLabel) 40 (Kraken.label! grindClaimSym) := by
  obtain ⟨A, e, h1, h2⟩ := vtable_D
  refine ⟨((file_at hostFacts2 data_D).slot (grindVtableLabel, 40, grindClaimSym) (by decide +kernel)).of_agree fun i hi ↦ out_V ?_, ?_⟩
  · show ¬ (0x10000000 ≤ (addrOf grindVtableLabel + BitVec.ofNat 64 40 + BitVec.ofNat 64 i).toNat ∧ (addrOf grindVtableLabel + BitVec.ofNat 64 40 + BitVec.ofNat 64 i).toNat < 0x10000400)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, e, nat_add (by omega)]
    omega
  · unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega

theorem topo_D (v : Nat) : TopologyAt 2 (dV v) := by
  obtain ⟨p, e, h1, h2, h3, h⟩ := (pool_readyT hostFacts2 ProverAsm.Witness.ColdFill.threads2 data_D).1.1
  obtain ⟨A, ea, l1, l2⟩ : ∃ A, addrOf topologyLabel = BitVec.ofNat 64 A ∧ 0x1000000 ≤ A ∧ A < 0x5000000 := ⟨_, hostFacts2.data _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
  have key : ∀ o < 20, ∀ i < 8, (dV v).get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = dD.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ out_V (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ea, nat_add (by omega)]
    omega)
  have k0 := key 0 (by decide)
  rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _] at k0
  exact ⟨p, e, h1.of_agree k0, h2.of_agree (key 8 (by decide)), h3.of_agree fun i hi ↦ key 16 (by decide) i (by omega), h⟩

end

/-- **All premises of `C208GrindFnCall` hold together with two threads**, before the first claim and before a later one. -/
theorem drain_two : ∃ (k kc ks : Nat) (x : MachineData) (u v : MachineState), Placed ProverX64V3Clmul.Pool.ParallelDrain.code k ∧ Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code kc ∧
    Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateShim.code ks ∧ Host.addrOf kc ≠ Host.addrOf ks ∧
    (Geo x ∧ Frm x u.data.dmem ∧ At x jobD 2 0 u.data ∧ Quot jobD 2 0 u.data ∧ TopologyAt 2 u.data.dmem ∧ u.pc = Host.addrOf (k + 35) ∧ reg u.data .r13 = jobD.vtable ∧
      VtableSlotAt u.data.dmem jobD.vtable 40 (Kraken.label! grindClaimSym) ∧ Apart (rspOf x - 80#64) 88 (jobD.vtable + 40#64) 8 ∧ Apart (reg x .rdi) poolBytes (jobD.vtable + 40#64) 8) ∧
    (Frm x v.data.dmem ∧ At x jobD 2 64 v.data ∧ Quot jobD 2 64 v.data ∧ TopologyAt 2 v.data.dmem ∧ v.pc = Host.addrOf (k + 71) ∧ reg v.data .r13 = (Kraken.label! grindClaimSym).toBitVec ∧ reg v.data .rbp = 1) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := drain_in
  obtain ⟨kc, hc⟩ : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code k :=
    placed2 (f := Transcript1.fFiatShamirProverFiatShamirStateClosure0) (Lists.in_Transcript1 (by simp [Transcript1.fns]))
  obtain ⟨ks, hs⟩ : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateShim.code k :=
    placed2 (f := Transcript1.fFiatShamirProverFiatShamirStateShim) (Lists.in_Transcript1 (by simp [Transcript1.fns]))
  obtain ⟨h1, h2, h3⟩ := at_D (v := 0) (by decide) 64 (UInt64.ofBitVec (addrOf grindVtableLabel)) 0
  obtain ⟨-, h5, h6⟩ := at_D (v := 64) (by decide) 56 (UInt64.ofBitVec (Kraken.label! grindClaimSym).toBitVec) 1
  obtain ⟨A, e, l1, l2⟩ := vtable_D
  have ea : (addrOf grindVtableLabel + 40#64).toNat = A + 40 := by rw [e, show 40#64 = BitVec.ofNat 64 40 from rfl, nat_add (by omega)]
  refine ⟨k, kc, ks, xD, ⟨uD 0 64 _ _, Host.addrOf (k + 35)⟩, ⟨uD 64 56 _ _, Host.addrOf (k + 71)⟩, hk, hc, hs, ?_,
    ⟨h1, h2, h3, ⟨(by decide : 0 < 512), rfl, (by decide : 64 ≤ 512 - 0), fun _ ↦ (by decide : 1 ≤ 64)⟩, topo_D 0, rfl, rfl, slot_D 0, ?_, ?_⟩, h5, h6, ⟨(by decide : 64 < 512), rfl, (by decide : 56 ≤ 512 - 64), fun _ ↦ (by decide : 1 ≤ 56)⟩, topo_D 64, rfl, rfl, rfl⟩
  · intro e
    have a : ∀ {F : List Directive} {n : Nat} {l : Label} {i : Instr}, Placed F n → F[0]? = some (.label l) → F[1]? = some (.instr i) → Host.addrOf n = Host.addrOf (n + 1) ∧ 0 < Host.layout.size (n + 1) ∧ Host.prog[n]? = some (.label l) :=
      fun hp h0 h1 ↦ ⟨(hp.label h0).symm.trans (Abort.label_next hp h0), Sym.instr_size_pos (Abort.at_index hp h1), Abort.at_index hp h0⟩
    obtain ⟨c1, c2, c3⟩ := a hc rfl rfl
    obtain ⟨s1, s2, s3⟩ := a hs rfl rfl
    have : kc = ks := by have := addr_unique c2 s2 (c1.symm.trans (e.trans s1)); omega
    subst this
    exact absurd (c3.symm.trans s3) (by decide)
  · refine .inr ?_
    show (addrOf grindVtableLabel + 40#64).toNat + 8 ≤ (0x20100008#64 - 80#64).toNat
    rw [ea, show (0x20100008#64 - 80#64).toNat = 0x200FFFB8 by decide]
    omega
  · refine .inr ?_
    show (addrOf grindVtableLabel + 40#64).toNat + 8 ≤ pE.toNat
    rw [ea, show pE.toNat = 0x10000080 by decide]
    omega

/-- **That part of C2.08 applies there**: `drain` calls the closure from both states, not its shim. -/
theorem drain_two_runs : ∃ (kc ks : Nat) (u v : MachineState), TopologyAt 2 u.data.dmem ∧ TopologyAt 2 v.data.dmem ∧
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf kc ∧ e.pc ≠ Host.addrOf ks) u ∧ Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf kc ∧ e.pc ≠ Host.addrOf ks) v := by
  obtain ⟨k, kc, ks, x, u, v, h1, h2, h3, h4, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, b1, b2, b3, b4, b5, b6, b7⟩ := drain_two
  have h := Deployment.C2.Target.C208GrindFnCall_holds
  exact ⟨kc, ks, u, v, a5, b4, ((h k kc ks x _ 2 0 u h1 h2 h3 h4 a1 a2 a3 a4).1 (.inl a6) a7 a8 a9 a10).mono fun _ ⟨_, _, h⟩ ↦ h,
    ((h k kc ks x _ 2 64 v h1 h2 h3 h4 a1 b1 b2 b3).2 (.inl b5) b6 b7).mono fun _ ⟨_, _, h⟩ ↦ h⟩

#guard_axioms drain_two
#guard_axioms drain_two_runs

end ProverAsm.Witness.DrainGrind

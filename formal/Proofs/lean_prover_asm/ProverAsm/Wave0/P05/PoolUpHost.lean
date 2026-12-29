import ProverAsm.Contract.Prove.TablesKept
import ProverAsm.Wave0.P05.PoolUp
import ProverAsm.Witness.ColdHost

/-!
# The premises of `P05PoolUp` hold together on a host

`poolUp_state`: one state of `cold_premises`' host, with `TOPOLOGY` detected (two threads), meets all of them. It says nothing of the setup's contract, and no
proof takes it as a premise's producer.
-/

namespace Wave0.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)

set_option Elab.async false

section
variable [Kraken.Labels] {rt : Runtime} {S off : Nat} {σ : RtState} {tb : BitVec 64} {line : BitVec 64 × Nat} {m : MachineData}

/-- `m` with `TOPOLOGY` detected: two threads. -/
def withTopology (m : MachineData) : MachineData :=
  { m with dmem := writeBytes m.dmem (addrOf topologyLabel) (fun i ↦ if i = 0 then 2 else 0) 24 }

theorem withTopology_get (q : BitVec 64) : (withTopology m).dmem.get? q =
    if (q - addrOf topologyLabel).toNat < 24 then some (if (q - addrOf topologyLabel).toNat = 0 then 2 else 0) else m.dmem.get? q :=
  get?_writeBytes _ _ _ _ 24 (by decide)

theorem withTopology_off {q : BitVec 64} (h : ¬ InRange (addrOf topologyLabel) 24 q) : (withTopology m).dmem.get? q = m.dmem.get? q := by
  rw [withTopology_get, ite_eq_right (show ¬ (q - addrOf topologyLabel).toNat < 24 from h)]

theorem withTopology_some {q : BitVec 64} (h : (m.dmem.get? q).isSome) : ((withTopology m).dmem.get? q).isSome := by
  rw [withTopology_get]
  split
  · rfl
  · exact h

theorem withTopology_word {o n v : Nat} (hn : o + n ≤ 24) (hv : v < 256 ^ n)
    (h : ∀ i < n, (if o + i = 0 then (2 : UInt8) else 0) = UInt8.ofNat (v / 256 ^ i)) :
    ProverAsm.Runtime.WordAt (withTopology m).dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v := by
  refine wordAt_of_digits hv fun i hi ↦ ?_
  have e : (addrOf topologyLabel + BitVec.ofNat 64 (o + i) - addrOf topologyLabel).toNat = o + i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ProverAsm.Runtime.add_ofNat_add, withTopology_get, e, ite_eq_left (show o + i < 24 by omega), h i hi]

theorem withTopology_at : TopologyAt 2 (withTopology m).dmem := by
  have h := withTopology_word (m := m) (o := 0) (n := 8) (v := 2) (by decide) (by decide) (by decide)
  rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _] at h
  exact ⟨2, 0, h, withTopology_word (o := 8) (n := 8) (v := 0) (by decide) (by decide) (by decide),
    withTopology_word (o := 16) (n := 4) (v := 0) (by decide) (by decide) (by decide), rfl, by decide⟩

/-- **A cold process whose `TOPOLOGY` is detected is cold.** -/
theorem withTopology_cold (h : ColdAt proveImage rt σ tb off line m) (hl : ImageLink proveImage tb) (hs : SetupStack proveImage S σ tb line m) :
    ColdAt proveImage rt σ tb off line (withTopology m) := by
  have ht : (Obj.static (topologyLabel, 24)).In proveImage := proveImage_statics.statics _ (by decide +kernel)
  have hown : ∀ q, σ.own q → ¬ InRange (addrOf topologyLabel) 24 q := fun q hq hx ↦ ((h.image _ (Obj.region (tb := tb) ht)).2 q hx).1 hq
  have hmap : ∀ q, InRange (addrOf topologyLabel) 24 q → (m.dmem.get? q).isSome := fun q hx ↦ (h.byte hs (Obj.region (tb := tb) ht) hx).1
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (addrOf topologyLabel) 24 (gotAddr l + BitVec.ofNat 64 i) := hl.got (Obj.region (tb := tb) ht)
  have hp : RtPost rt S σ σ (InRange (addrOf topologyLabel) 24) m (withTopology m) :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ hq ↦ withTopology_some hq⟩, rt.inv_frame σ _ _ h.run.1 fun q hq ↦ withTopology_off (hown q hq),
      LiveApart.kept h.run.2.1 fun _ hq ↦ withTopology_some hq, fun q hq ↦ withTopology_off fun hx ↦ hq (.inr (.inr (.inl hx))), fun _ hq ↦ .inl hq,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame h.run.2.2 fun l hlt i hi ↦ withTopology_off (hgot l hlt i hi), rfl, rfl⟩
  have k : SetupKept S σ σ tb (.static (topologyLabel, 24) :: topoObjs) m (withTopology m) :=
    .of_post hp rfl (fun _ hq ↦ ⟨_, List.mem_cons_self, hq⟩) (fun _ hq ↦ .inl hq) (fun _ hb hn ↦ absurd hb hn) (fun _ hb ↦ hb) fun q _ hq ↦ by
      rw [withTopology_off fun hx ↦ ProverAsm.Runtime.not_none_of_some (hmap q hx) hq]
      exact hq
  obtain ⟨v1, v2, -⟩ := cold_values (tb := tb) (d := m.dmem) (d' := (withTopology m).dmem) fun o ho q hq ↦ withTopology_off fun hx ↦
    obj_disjoint hl (setupObj_in setup_sub_prove ((by decide +kernel : ∀ o ∈ coldObjs, o ∈ setupObjs) o ho)) ht
      ((by decide +kernel : ∀ o ∈ coldObjs, o ≠ .static (topologyLabel, 24)) o ho) hq hx
  exact h.after_topology hl hs setup_sub_prove hp k (v1 h.std) (v2 h.random)

theorem withTopology_stack (h : SetupStack proveImage S σ tb line m) : SetupStack proveImage S σ tb line (withTopology m) :=
  ⟨⟨h.stack.1, h.stack.2.1, fun i hi ↦ withTopology_some (h.stack.2.2 i hi)⟩, h.off, h.got, h.df, h.align⟩

end

/-- **All premises of `P05PoolUp` on the state, in one state**: no pool, two threads, the call's stack, and `TABLES` with no buffer yet. -/
theorem poolUp_state [Host] {G C : Kraken.Label → Nat} (hF : HostFacts G C) {S : Nat} (hS : S ≤ 0x4000) :
    ∃ m, ImageLink proveImage tbP ∧ ColdAt proveImage (wrt 64) σ0 tbP (C scratchDtpoffLabel) scratchEmpty m ∧
      SetupStack proveImage S σ0 tbP scratchEmpty m ∧ TopologyAt 2 m.dmem ∧ (∀ b ∈ gPowBlocks m.dmem, b ∈ σ0.live) ∧
      ∀ q, InRange (lineBlock scratchEmpty).1 (lineBlock scratchEmpty).2 q → ¬ InRegions (gPowBlocks m.dmem) q := by
  obtain ⟨hc, hl, hs⟩ := cold_premises hF hS
  have hw := tables_word (loaded hF) proveImage_statics
  have ht : (Obj.static (topologyLabel, 24)).In proveImage := proveImage_statics.statics _ (by decide +kernel)
  have hg : (Obj.static (gPowTablesLabel, 56)).In proveImage := proveImage_statics.statics _ (by decide +kernel)
  have e : gPowBlocks (withTopology (mP G C)).dmem = [] := by
    rw [gPowBlocks_same fun i hi ↦ withTopology_off fun hx ↦ obj_disjoint hl hg ht (by decide +kernel) (ProverAsm.Runtime.inRange_add hi) hx]
    refine gPowBlocks_none ?_
    rw [show addrOf gPowTablesLabel + 48#64 = addrOf gPowTablesLabel + BitVec.ofNat 64 48 from rfl, hw.2]
    decide
  refine ⟨withTopology (mP G C), hl, withTopology_cold hc hl hs, withTopology_stack hs, withTopology_at, ?_, ?_⟩ <;> rw [e]
  · exact fun _ hb ↦ absurd hb List.not_mem_nil
  · exact fun _ _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil

#guard_axioms withTopology_cold
#guard_axioms poolUp_state

end Wave0.Runtime

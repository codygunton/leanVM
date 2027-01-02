import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Call
import ProverAsm.Contract.KeccakGkr.FromCommitted
import ProverAsm.Heavy

/-!
# A call of `Witness::from_committed` with two threads

`from_committed_at`: the whole precondition of `from_committed` (`FromCommittedPre`) holds at one state of the two-thread model host, with a ready pool whose second worker is there, for the committed column of one step.
It is for any data of the call that have this column at `0x20040000`, and for each host with the addresses `HostFacts` and `ThreadFacts`, and uses no place of the library's code.
-/

namespace ProverAsm.Witness.KeccakTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.KeccakGkr

/-- What the function and its callees read is in the image. -/
theorem fc_tables : ∀ t ∈ fromCommittedTables, t ∈ proveImageAll.tables := by decide +kernel
theorem fc_slots : ∀ v ∈ fromCommittedVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel
theorem fc_aligns : ∀ a ∈ fcAligns, a.1 ∈ proveLabels ∧ a.2 ∣ 0x4000 := by decide +kernel

/-- **The registers and the memory at the call**: the result goes to the caller's frame. -/
def mFc [Host] [End] (es : List ProverAsm.Witness.Commit.Ent) (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x22000008, rdi := 0x220001F0, rsi := 9, rdx := 12, rcx := 1, r8 := 0x20040000, r9 := 0x8000 }
  dmem := dT G C es
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

section
variable [Host] [End] {es : List ProverAsm.Witness.Commit.Ent} {G C : Label → Nat}

theorem fc_regions : fromCommittedRegions (mFc es G C) colV = [(BitVec.ofNat 64 0x220001F0, 88), (BitVec.ofNat 64 0x20040000, 262144)] := by
  show [(BitVec.ofNat 64 0x220001F0, 88), (BitVec.ofNat 64 0x20040000, 8 * colV.size)] = _
  rw [colV_size]
  exact congrArg (fun n ↦ [_, (BitVec.ofNat 64 0x20040000, n)]) (by decide : 8 * 2 ^ 15 = 262144)

omit [End] in
/-- The clauses on regions, for the library that owns the hole. -/
theorem regions_hole {m : MachineData} {S : Nat} {rs ts : List (BitVec 64 × Nat)} (h : RegionsRo sT m S rs ts) (hp : ∀ r, r ∈ rs ∨ r ∈ ts → r.1.toNat + r.2 ≤ 2 ^ 62) : RegionsRo sK m S rs ts := by
  have key : ∀ r, r ∈ rs ∨ r ∈ ts → ∀ i < r.2, ¬ InHole (off r.1 i) := fun r hr i hi hh ↦ by
    have h1 := hp r hr
    have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := r.1) hi)
    have h3 : 2 ^ 62 ≤ (r.1 + BitVec.ofNat 64 i).toNat := hh.1
    omega
  exact ⟨⟨fun r hr ↦ ⟨(h.1.1 r hr).1, fun i hi ho ↦ ho.elim ((h.1.1 r hr).2.1 i hi) (key r (.inl hr) i hi), (h.1.1 r hr).2.2⟩, h.1.2⟩,
    fun r hr ↦ ⟨(h.2.1 r hr).1, fun i hi ho ↦ ho.elim ((h.2.1 r hr).2.1 i hi) (key r (.inr hr) i hi), (h.2.1 r hr).2.2⟩, h.2.2⟩

omit [Host] [End] in
theorem rodata_hole {d : DataMem} {L : List (BitVec 64 × Nat)} (h : RodataSafe sT pE wE 2 d L) (hU : NoneOf InHole d) : RodataSafe sK pE wE 2 d L := fun r hr ↦
  ⟨(h r hr).1, fun i hi ↦ ⟨fun ho ↦ ho.elim ((h r hr).2 i hi).1 (hU.absurd ((h r hr).1 i hi)), ((h r hr).2 i hi).2⟩⟩

theorem shared_hole (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {m : MachineData} (hm : m.dmem = dT G C es) {S : Nat} {rs ro : List (BitVec 64 × Nat)} (h : SharedApart sT S pE wE 2 cellW (scW C) rs m ro) :
    SharedApart sK S pE wE 2 cellW (scW C) rs m ro := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun q hq ↦ ?_, fun h q hq ↦ ?_, h6⟩
  · obtain ⟨a, b, c⟩ := h4 q hq
    refine ⟨a, fun ho ↦ ho.elim b fun hh ↦ ?_, c⟩
    have h62 : 2 ^ 62 ≤ q.toNat := hh.1
    rw [hm] at hq
    rcases busy_at hF hT hD hq with (hb | hb | hb | hb) | hb | ⟨s, -, hb⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := win_low hF hb
      omega
  · obtain ⟨a, b, c⟩ := h5 h q hq
    refine ⟨a, fun ho ↦ ho.elim b fun hh ↦ ?_, c⟩
    have h62 : 2 ^ 62 ≤ q.toNat := hh.1
    obtain ⟨r, hr, hin⟩ := ro_fixed hq
    have := (fixed_off hF hr hin).1
    omega

/-- **`from_committed`'s precondition with two threads**, for any data `es` of the call with the column. -/
theorem from_committed_at (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) (hc : HoldsAt (dT G C es) (BitVec.ofNat 64 0x20040000) (colV.toList.flatMap K.toBytes)) {B S : Nat} (hS : S ≤ 0x100000) :
    FromCommittedPre ((wrt B).unmapped InHole) S sK 2 pE wE cellW (scW C) ⟨9, 12⟩ 1 colV (mFc es G C) := by
  have hs : StackAt (mFc es G C) S 0x21F00000 0x22000008 := stack_keccak rfl hS
  have hx := index_args (G := G) hF hT hD
  have ha : ArgRegs (fromCommittedRegions (mFc es G C) colV) 0x21F00000 0x22000008 := by
    rw [fc_regions]
    exact arg_regs hF (by decide) (by unfold Apart; decide)
  have hix : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel], Still r := still_index (ls := [inTaskTlsIndexLabel]) hF fun l h ↦ by
    obtain rfl := List.mem_singleton.mp h
    exact inTask_index
  have hts : ∀ t ∈ tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel], Still t := fun t h ↦ by
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).elim (still_tables hF fc_tables t) (still_vtables hF fc_slots t)
    · exact hix t h
  have hL : ∀ r ∈ fromCommittedRegions (mFc es G C) colV ++ tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ [((scW C).tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel], (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨
        r ∈ tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] := fun r h ↦ by
    simp only [List.mem_append] at h ⊢
    rcases h with (((h | h) | h) | h) | h
    · exact .inl (ha.calm r h)
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inl (List.mem_singleton.mp h))
    · exact .inr (.inr (.inr h))
  refine ⟨rfl, by show (BitVec.ofNat 64 0x22000008).toNat % 16 = 8; decide, rtPre_unmapped (rt := wrt B) (hs.rtPre hF hD rfl) (none_hole hD), ready_two hF hT hD, rfl, rfl, validV, rfl, by show 1 ≤ 2 ^ 9; decide, by show (0x8000#64).toNat = colV.size; rw [colV_size]; decide, ⟨by rw [Array.length_toList, colV_size]; show (BitVec.ofNat 64 0x20040000).toNat + 8 * 2 ^ 15 ≤ 2 ^ 64; decide, hc⟩,
    by rw [colV_size]; show 25 * 2 ^ 9 ≤ 2 ^ 15; decide, by decide, dT_mapped (A := 0x220001F0) hD (by decide), hs.tables hF hD rfl fc_tables, fun a h ↦ ?_, fun v hv ↦ vtables_at hF hD fc_slots hv, rc_at hF hD, hx.1.1, hx.1.2, hx.2,
    regions_hole (ha.regions hF hT hts hs) (fun r h ↦ ?_), args_scratch hT hts hL, args_panic hF hT hD rfl hL hts hs, rodata_hole (args_rodata hF hD rfl (ts := tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) (fun t h ↦ ?_) (fun r h ↦ ?_)) (none_hole hD), shared_hole hF hT hD rfl (args_shared hF hT hD rfl hL hts hs), fun p hp ↦ hs.scratch hF hT hp, hole_unmapped hD⟩
  · obtain ⟨hl, k, hk⟩ := fc_aligns a h
    have hp := part_at hF hl (o := 0) (n := 0) (by decide)
    have e : (addrOf a.1).toNat = idxAddr proveLabels a.1 := (congrArg BitVec.toNat (BitVec.add_zero (addrOf a.1))).symm.trans hp.1
    rw [e, idxAddr]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans ⟨k, hk⟩ (by decide)) (Nat.dvd_trans ⟨k, hk⟩ (Nat.dvd_mul_right _ _)))
  · rcases h with h | h
    · rcases List.mem_append.mp h with h | h
      · have := (ha.place r h).2.1
        omega
      · obtain rfl := List.mem_singleton.mp h
        have : ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat < 0x30000098 := (it_at hT).2
        dsimp only
        omega
    · have := (hts r h).2.1
      omega
  · simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact still_tables hF fc_tables t h
    · exact still_vtables hF fc_slots t h
    · obtain rfl := List.mem_singleton.mp h
      exact still_rc hF
    · exact hix t h
  · simp only [List.mem_append] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)

end

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.from_committed_at

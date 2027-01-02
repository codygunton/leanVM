module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Args

/-!
# A state that meets `ood_sample`'s precondition (C1.07)

`ood_pre_two`: `OodPre` holds at `mOod`, with two threads and at most 65536 bytes of stack. RSP is `0x20100000`. The
message is eight words `0` at `0x20003000`, and `log_n` is `3`. The `ProverState` at `960(%rsp)` has a sponge whose
state is zero, and an empty proof with a buffer of 64 bytes, the live block `qT` of the runtime's state. It is no state
that a run of `prove_execution` is shown to reach.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent zs)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (oodRo)

@[expose] public section

/-- The call's data: the frame's words, the `ProverState` and the message. -/
def esO : List Ent := [
  (0x20100078#64, 8, Commit.w 3), (0x20100088#64, 8, Commit.w 0), (0x201000A0#64, 8, Commit.w 0x20003000),
  (0x201003C0#64, 240, List.replicate 240 0), (0x201004B0#64, 8, Commit.w 64), (0x201004B8#64, 8, Commit.w 0x100004D0),
  (0x201004C0#64, 8, Commit.w 0), (0x201004C8#64, 8, Commit.w 0), (0x201004D0#64, 8, Commit.w 0),
  (0x201004D8#64, 8, Commit.w 0), (0x201006A0#64, 8, Commit.w 0), (0x20003000#64, 64, (zs 8).flatMap K.toBytes)]

/-- Their places. -/
def layO : List (BitVec 64 × Nat) := [
  (0x20100078#64, 8), (0x20100088#64, 8), (0x201000A0#64, 8), (0x201003C0#64, 240), (0x201004B0#64, 8), (0x201004B8#64, 8),
  (0x201004C0#64, 8), (0x201004C8#64, 8), (0x201004D0#64, 8), (0x201004D8#64, 8), (0x201006A0#64, 8), (0x20003000#64, 64)]

/-- The arguments' regions: the `ProverState`, the proof's buffer, the message, the claim. -/
def rsO : List (BitVec 64 × Nat) := [(0x201003C0#64, 288), (qT, 64), (0x20003000#64, 64), (0x20100938#64, 56)]

/-- The frame's slots that the fragment writes. -/
def frO : List (BitVec 64 × Nat) :=
  [(0x20100140#64, 24), (0x201001E0#64, 40), (0x20100540#64, 24), (0x20100890#64, 168), (0x20100970#64, 16)]

/-- **The state at 3677**, `ood_sample`'s start: R14 the message's word count. -/
def mOod [Host] [End] (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100000, r14 := 8 }
  dmem := dT G C esO
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

public section

theorem data_ood : Data esO where
  len := by
    unfold esO Commit.w
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NativeRustc.length_wordBytes,
      ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_replicate]
    decide
  lay := by
    rw [show esO.map (fun e ↦ (e.1, e.2.1)) = layO from rfl]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layO, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (show _ ∈ esO.map (fun e ↦ (e.1, e.2.1)) from List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem ood_place : ∀ r ∈ rsO, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ 0x200F0000 ∨ 0x20100000 + 8 ≤ r.1.toNat) := by decide

theorem slots_place : ∀ r ∈ frO, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ 0x200F0000 ∨ 0x20100000 + 8 ≤ r.1.toNat) := by decide

theorem slots_apart : ∀ r ∈ frO, ∀ s ∈ rsO, Apart r.1 r.2 s.1 s.2 := by
  unfold Apart
  decide

section
variable [Host] {G C : Label → Nat} {S : Nat}

theorem ood_args (hF : HostFacts G C) : ArgRegs rsO 0x200F0000 0x20100000 :=
  arg_regs hF ood_place (by unfold Apart; decide)

theorem ood_slots (hF : HostFacts G C) : ArgRegs frO 0x200F0000 0x20100000 :=
  arg_regs hF slots_place (by unfold Apart; decide)

variable [End]

theorem word_ood {a : BitVec 64} {v : Nat} (h : (a, 8, Commit.w v) ∈ esO) (hv : v < 2 ^ 64) :
    WordAt (dT G C esO) a 8 v := by
  have := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat v) (dT_holds (G := G) (C := C) data_ood _ h)
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at this

theorem usize_ood {a : BitVec 64} {v : Nat} (h : (a, 8, Commit.w v) ∈ esO) (hv : v < 2 ^ 64) :
    UsizeAt (dT G C esO) a v := ⟨hv, dT_holds data_ood _ h⟩

omit [End] in
/-- The regions of `OodPre`: calm ones, `IN_TASK`'s byte, read-only ones. -/
theorem ood_kinds (hF : HostFacts G C) {T V X U : List (BitVec 64 × Nat)} (hr : ∀ r ∈ T ++ V ++ X ++ U, r ∈ oodRo) :
    ∀ r ∈ rsO ++ T ++ V ++ X ++ [(itT, 1)] ++ U ++ frO, (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ oodRo :=
  fun r h => by
  simp only [List.mem_append, List.mem_singleton] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact .inl ((ood_args hF).calm r h)
  · exact .inr (.inr (hr r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))
  · exact .inr (.inr (hr r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
  · exact .inr (.inr (hr r (List.mem_append_left _ (List.mem_append_right _ h))))
  · exact .inr (.inl h)
  · exact .inr (.inr (hr r (List.mem_append_right _ h)))
  · exact .inl ((ood_slots hF).calm r h)

/-- **`ood_sample`'s precondition holds at `mOod`.** -/
theorem ood_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    OodPre (wrt 64) S sT 2 pE wE cellW (scW C) proveOodLoc spongeZ [] qT 64 (zs 8) (mOod G C) := by
  have hD := data_ood
  have hs : StackAt (mOod G C) S 0x200F0000 0x20100000 := ⟨rfl, by omega, by decide, by decide⟩
  have hx := index_args (G := G) hF hT hD
  have hi := it_at hT
  have w120 : frameWord (mOod G C) 120 = 3 := (word_ood (a := 0x20100078#64) (List.mem_of_getElem? (i := 0) rfl) (by decide)).2
  have w136 : frameWord (mOod G C) 136 = 0 := (word_ood (a := 0x20100088#64) (List.mem_of_getElem? (i := 1) rfl) (by decide)).2
  have w160 : frameWord (mOod G C) 160 = 0x20003000 := (word_ood (a := 0x201000A0#64) (List.mem_of_getElem? (i := 2) rfl) (by decide)).2
  have w1696 : frameWord (mOod G C) 1696 = 0 := (word_ood (a := 0x201006A0#64) (List.mem_of_getElem? (i := 10) rfl) (by decide)).2
  have hstack : proveOodLoc.stack (mOod G C) = 0x20003000#64 := congrArg (BitVec.ofNat 64) w160
  have hlog : proveOodLoc.logN (mOod G C) = 3 := w120
  have hlen : proveOodLoc.stackLen (mOod G C) = 8 := rfl
  have hps : proveOodLoc.ps (mOod G C) = 0x201003C0#64 := rfl
  have hclaim : proveOodLoc.claim (mOod G C) = 0x20100938#64 := rfl
  have hframe : proveOodLoc.frame (mOod G C) = frO := rfl
  have hzs : (zs 8).length = 8 := List.length_replicate
  have hreg : proveOodLoc.regions (mOod G C) qT 64 (zs 8).length = rsO := by
    unfold OodLoc.regions
    rw [hstack, hzs, hps, hclaim]
    rfl
  have hk := ood_kinds (G := G) hF (T := tableRegions oodTables)
    (V := vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)))
    (X := [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
    (U := tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) fun _ h => h
  have hf : rspOf (mOod G C) - BitVec.ofNat 64 8 = 0x200FFFF8#64 := by
    show 0x20100000#64 - BitVec.ofNat 64 8 = _
    decide
  have hframeC : ∀ q, InRange 0x200FFFF8#64 (2888 + 8) q → Calm q := fun q h => by
    have := rgN (A := 0x200FFFF8) (n := 2896) h (by decide)
    exact calm_area hF ⟨by omega, by omega⟩
  have hmap : ∀ r ∈ rsO ++ frO, Mapped (dT G C esO) r.1 r.2 := fun r hr => by
    have h : ∀ r ∈ rsO ++ frO, r.1.toNat + r.2 ≤ 0x40001000 := by decide
    have := dT_mapped (G := G) (C := C) hD (h r hr)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  unfold OodPre
  dsimp only
  rw [hreg, hframe, hstack, hlog, hlen, hps, hclaim]
  refine ⟨rfl, show (0x20100000#64).toNat % 16 = 0 by decide, ?_, hs.rtPre hF hD rfl, pool_readyT hF hT hD, ⟨?_, ?_⟩,
    hs.tables hF hD rfl fun t ht => oodTables_mem ht, fun v hv => vtables_at hF hD oodSlots hv,
    ((file_at hF hD).table _ rc_table).1,
    ⟨_, state_zero, dT_holds hD (0x201003C0#64, 240, List.replicate 240 0) (List.mem_of_getElem? (i := 3) rfl)⟩, rfl,
    ⟨64, usize_ood (a := 0x201004B0#64) (List.mem_of_getElem? (i := 4) rfl) (by decide),
      usize_ood (a := 0x201004B8#64) (v := 0x100004D0) (List.mem_of_getElem? (i := 5) rfl) (by decide),
      usize_ood (a := 0x201004C0#64) (List.mem_of_getElem? (i := 6) rfl) (by decide), by decide, by decide, by decide,
      by unfold NoWrap; decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    usize_ood (a := 0x201004B0#64) (List.mem_of_getElem? (i := 4) rfl) (by decide), usize_ood (a := 0x201004C8#64) (List.mem_of_getElem? (i := 7) rfl) (by decide),
    ⟨0, usize_ood (a := 0x201004D0#64) (List.mem_of_getElem? (i := 8) rfl) (by decide)⟩, usize_ood (a := 0x201004D8#64) (List.mem_of_getElem? (i := 9) rfl) (by decide),
    List.mem_cons_self, by decide, ⟨by unfold NoWrap; decide, dT_holds hD (0x20003000#64, 64, (zs 8).flatMap K.toBytes) (List.mem_of_getElem? (i := 11) rfl)⟩, hzs.symm, by decide, by decide, by decide,
    by decide, hmap (0x20100938#64, 56) (by decide), (ood_args hF).regions hF hT (still_ood hF) hs,
    fun r hr => hmap r (List.mem_append_right _ hr), ?_, args_scratch hT (still_ood hF) hk, args_panic hF hT hD rfl hk (still_ood hF) hs,
    args_rodata hF hD rfl (still_ood hF) ?_, ⟨args_rodata hF hD rfl (still_ood hF) ?_, fun p hp => hs.scratch hF hT hp, hx.1.1, hx.1.2, hx.2⟩,
    args_rodata hF hD rfl (still_ood hF) ?_, index_at hF hD oodIndex_mem.2⟩
  · obtain ⟨f1, f2, -, f4, -, f6, f7, f8⟩ := frame_commit (G := G) (S := S) hF hT hS
    refine ⟨f1, f2, dT_mapped (A := 0x20100000) hD (by decide), f4, ?_, f6, f7, f8⟩
    rw [hf]
    refine args_shared hF hT hD rfl (fun r hr => ?_) (still_ood hF) hs
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl hframeC
    · exact hk r hr
  · show reg (mOod G C) .rbp = BitVec.ofNat 64 (frameWord (mOod G C) 1696)
    rw [w1696]
    rfl
  · show reg (mOod G C) .r13 = BitVec.ofNat 64 (frameWord (mOod G C) 136)
    rw [w136]
    rfl
  · intro q ⟨r, hr, h1⟩ ⟨s, hs', h2⟩
    have hr1 := slots_place r hr
    have h1' := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h1
    have hlow : 0x20000000 ≤ r.1.toNat := by
      have h : ∀ r ∈ frO, 0x20000000 ≤ r.1.toNat := by decide
      exact h r hr
    have hrs : s ∈ rsO ∨ s = (itT, 1) ∨ s ∈ oodRo := by
      simp only [List.mem_append, List.mem_singleton] at hs'
      rcases hs' with ((((h | h) | h) | h) | h) | h
      · exact .inl h
      · exact .inr (.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))
      · exact .inr (.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
      · exact .inr (.inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr h))))
      · exact .inr (.inl h)
      · exact .inr (.inr (List.mem_append_right _ h))
    rcases hrs with h | rfl | h
    · have h3 := slots_apart r hr s h
      have h4 := (ood_place s h).2.1
      have h5 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h2
      unfold Apart at h3
      omega
    · obtain rfl : q = itT := byte_one h2
      omega
    · have := (ro_quiet hF h h2).1
      omega
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · rcases List.mem_cons.mp h with h | h
      · exact .inr h
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ h))
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
    · obtain rfl := List.mem_singleton.mp h
      exact .inl (List.mem_append_right _ List.mem_cons_self)
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact .inl (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

end

end

#guard_axioms ood_pre_two

end ProverAsm.Witness.TwoState

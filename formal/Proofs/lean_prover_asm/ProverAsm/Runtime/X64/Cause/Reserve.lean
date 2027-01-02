module

public import ProverAsm.Runtime.X64.Cause.Library
public import ProverAsm.Runtime.X64.ReserveVerifier
import ProverAsm.Heavy

/-!
# The growth of a vector: a failed allocation has a refused request before it, in the same execution

- `EndOf s`: the addresses where a function ends that is entered at `s`: its return address, and the two handlers for a failed allocation.
- **`ends_named`**: a function of the prover whose theorem says, on each host where the allocator meets its contracts, "it returns, or it is at a handler, and `Host.refuses`". In each execution `r` beside a library of that kind it returns, or is at a handler with `NoMemory r i j`.
- **`reserve_named`**: this for the pinned `do_reserve_and_handle` of the verifier, with its `finish_grow`.
- `reserve_granted`: where no request of the call was refused, it returns. The stop is excluded, though the library refuses other requests.
-/

namespace ProverAsm.Runtime.Cause

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (ReservePostFor)
open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.ReserveVerifier
open ProverX64V3Clmul.DispKit (BackFrom Trace)

@[expose] public section

/-- **The addresses where a function ends** that is entered at `s`. -/
def EndOf [Kraken.Labels] (s : MachineState) (a : Int64) : Prop := a = retOf s.data ∨ a = Kraken.label! handleAllocErrorLabel ∨ a = Kraken.label! rawVecHandleErrorLabel

/-- **The code `F` at `k` has nothing at an address of `B`.** -/
def Off [Host] (B : Int64 → Prop) (F : List Directive) (k : Nat) : Prop := ∀ i < F.length, 0 < Host.layout.size (k + i) → ¬ B (Host.addrOf (k + i))

/-- The host at which the function's theorem is used: data where the function ends, and a refused request only if `why`. -/
@[instance_reducible] noncomputable def atEnds (K : Host) (s : MachineState) (why : Prop) : Host :=
  K.second (@EndOf (@instLabelsOfHost K) s) (fun a b ↦ @Refused (@instLabelsOfHost K) a b ∧ ¬ why) why

/-- **The same, for a function that can dispatch to the pool or record a destructor.** -/
@[instance_reducible] noncomputable def atEndsAll (K : Host) (s : MachineState) (why : Prop) : Host :=
  K.second (@EndOf (@instLabelsOfHost K) s) (fun a b ↦ @Failed (@instLabelsOfHost K) a b ∧ ¬ why) why

end

public section

variable {K : Host} {rt : Runtime} {S : Nat} {r : Nat → MachineState} {i : Nat}

/-- **A failure of a function has a refused request before it, in the same execution.** `T`: the function's theorem, at each `atEnds`. The place `j` is the first one where the function can end. -/
theorem ends_named (hr : @Trace K r) (hbase : (r 0).data.fsBase = K.tp) (hE : ∀ a, @EndOf (@instLabelsOfHost K) (r i) a → ¬ (@Host.library K).entry a) {Q : MachineData → Prop}
    (T : ∀ why : Prop, Eventually (@NativeRustcX64.step1 (atEnds K (r i) why) (@Host.exe (atEnds K (r i) why)))
      (fun st ↦ (BackFrom (r i).data st ∧ Q st.data) ∨ @AtHandler (@instLabelsOfHost K) st ∧ why) (r i)) :
    ∃ j, i ≤ j ∧ (∀ a, i ≤ a → a < j → ¬ @EndOf (@instLabelsOfHost K) (r i) (r a).pc) ∧
      ((BackFrom (r i).data (r j) ∧ Q (r j).data) ∨ @AtHandler (@instLabelsOfHost K) (r j) ∧ @NoMemory (@instLabelsOfHost K) r i j) := by
  obtain ⟨j, h1, h2, h3⟩ := ends_with_cause hr hbase hE (fun _ h ↦ .inl h.1.1) (fun _ h ↦ .inr (h.imp id (·.1))) T
  exact ⟨j, h1, h2, h3.imp_right fun ⟨h4, a, h5, h6, _, h7⟩ ↦ ⟨h4, a, a + 1, h5, Nat.lt_succ_self a, h6, h7⟩⟩

/-- **`ends_named` for a function that can dispatch to the pool or record a destructor**: the failure has one of the three causes. If a dispatch stopped at a handler, `r` is at this handler: `j` is the place of the dispatch's answer. -/
theorem ends_named_all (hr : @Trace K r) (hbase : (r 0).data.fsBase = K.tp) (hE : ∀ a, @EndOf (@instLabelsOfHost K) (r i) a → ¬ (@Host.library K).entry a) {Q : MachineData → Prop}
    (T : ∀ why : Prop, Eventually (@NativeRustcX64.step1 (atEndsAll K (r i) why) (@Host.exe (atEndsAll K (r i) why)))
      (fun st ↦ (BackFrom (r i).data st ∧ Q st.data) ∨ @AtHandler (@instLabelsOfHost K) st ∧ why) (r i)) :
    ∃ j, i ≤ j ∧ (∀ a, i ≤ a → a < j → ¬ @EndOf (@instLabelsOfHost K) (r i) (r a).pc) ∧
      ((BackFrom (r i).data (r j) ∧ Q (r j).data) ∨ @AtHandler (@instLabelsOfHost K) (r j) ∧ @NoMemoryOr (@instLabelsOfHost K) r i j) ∧
      ∀ a, i ≤ a → a < j → @AtHandler (@instLabelsOfHost K) (r (a + 1)) → j = a + 1 := by
  have hB : ∀ st, @AtHandler (@instLabelsOfHost K) st → @EndOf (@instLabelsOfHost K) (r i) st.pc := fun _ h ↦ .inr (h.imp id (·.1))
  obtain ⟨j, h1, h2, h3⟩ := ends_with_cause hr hbase hE (fun _ h ↦ .inl h.1.1) hB T
  refine ⟨j, h1, h2, h3.imp_right fun ⟨h4, a, h5, h6, _, h7⟩ ↦ ⟨h4, ?_⟩, fun a h4 h5 h6 ↦ Nat.le_antisymm (Nat.le_of_not_lt fun h ↦ h2 (a + 1) (by omega) h (hB _ h6)) h5⟩
  rcases h7 with h7 | h7 | h7
  · exact .inl ⟨a, a + 1, h5, Nat.lt_succ_self a, h6, h7⟩
  · exact .inr (.inl ⟨a, h5, h6, h7⟩)
  · exact .inr (.inr ⟨a, h5, h6, h7⟩)

/-- **The verifier's `do_reserve_and_handle`, in one execution**: from its entry at the place `i` it returns with the vector grown, or is at a handler for a failed allocation, and then a request for memory inside this call got none.

`L`: each answer of the allocator is as its contract says; nothing is said of a cause. `hE`, `o1`, `o2`: the return address and the handlers are no entries of the library, and not in the code of the two functions. -/
theorem reserve_named {k kf size : Nat} {σ : RtState} {h : VecHdr} (L : @AllocAnswers K rt S) (hp : @NativeRustcX64.Placed K ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (hpf : @NativeRustcX64.Placed K ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) (hsize : 8 ≤ size) (hr : @Trace K r) (hbase : (r 0).data.fsBase = K.tp)
    (hpc : (r i).pc = @Kraken.Labels.label! (@instLabelsOfHost K) reserveSym) (hpre : @ReservePre (@instLabelsOfHost K) rt (S + 128) size σ h (r i).data) (hfit : GrowFits size h (r i).data)
    (hE : ∀ a, @EndOf (@instLabelsOfHost K) (r i) a → ¬ (@Host.library K).entry a) (o1 : @Off K (@EndOf (@instLabelsOfHost K) (r i)) ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (o2 : @Off K (@EndOf (@instLabelsOfHost K) (r i)) ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) :
    ∃ j, i ≤ j ∧ (∀ a, i ≤ a → a < j → ¬ @EndOf (@instLabelsOfHost K) (r i) (r a).pc) ∧
      ((BackFrom (r i).data (r j) ∧ @ReservePostFor (@instLabelsOfHost K) size 8 rt (S + 128) σ h (r i).data (r j).data) ∨ @AtHandler (@instLabelsOfHost K) (r j) ∧ @NoMemory (@instLabelsOfHost K) r i j) := by
  refine ends_named hr hbase hE fun why ↦ ?_
  obtain ⟨c1, -, c3, -⟩ := L.second (B := @EndOf (@instLabelsOfHost K) (r i)) (no := fun a b ↦ @Refused (@instLabelsOfHost K) a b ∧ ¬ why) (why := why) fun s t h1 h2 ↦ Classical.byContradiction fun h ↦ h2 ⟨h1, h⟩
  have t := @reserve_verifier_alloc (atEnds K (r i) why) k kf rt (S + 128) S size (second_placed hp o1) (second_placed hpf o2) c1 c3 (Nat.le_refl _) hsize σ h (r i).data
    (by unfold atEnds; rw [second_labels]; exact ⟨hpre, hfit⟩)
  unfold atEnds at t ⊢
  unfold AllocStopIf AllocStop at t
  rw [second_labels, ← hpc] at t
  exact eventually_weaken _ _ _ _ (fun st h ↦ h.imp (fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩) fun h ↦ h.2 trivial) t

/-- **Where each request of the call was granted, it returns**: with the premises of `reserve_named`, and no refused request in `r` from `i` on. The library can refuse other requests. -/
theorem reserve_granted {k kf size : Nat} {σ : RtState} {h : VecHdr} (L : @AllocAnswers K rt S) (hp : @NativeRustcX64.Placed K ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (hpf : @NativeRustcX64.Placed K ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) (hsize : 8 ≤ size) (hr : @Trace K r) (hbase : (r 0).data.fsBase = K.tp)
    (hpc : (r i).pc = @Kraken.Labels.label! (@instLabelsOfHost K) reserveSym) (hpre : @ReservePre (@instLabelsOfHost K) rt (S + 128) size σ h (r i).data) (hfit : GrowFits size h (r i).data)
    (hE : ∀ a, @EndOf (@instLabelsOfHost K) (r i) a → ¬ (@Host.library K).entry a) (o1 : @Off K (@EndOf (@instLabelsOfHost K) (r i)) ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (o2 : @Off K (@EndOf (@instLabelsOfHost K) (r i)) ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) (hno : ∀ j, ¬ @NoMemory (@instLabelsOfHost K) r i j) :
    ∃ j, i ≤ j ∧ BackFrom (r i).data (r j) ∧ @ReservePostFor (@instLabelsOfHost K) size 8 rt (S + 128) σ h (r i).data (r j).data :=
  have ⟨j, h1, _, h2⟩ := reserve_named L hp hpf hsize hr hbase hpc hpre hfit hE o1 o2
  ⟨j, h1, h2.resolve_right fun h ↦ hno j h.2⟩

end

end ProverAsm.Runtime.Cause

#guard_axioms ProverAsm.Runtime.Cause.ends_named
#guard_axioms ProverAsm.Runtime.Cause.ends_named_all
#guard_axioms ProverAsm.Runtime.Cause.reserve_named
#guard_axioms ProverAsm.Runtime.Cause.reserve_granted

module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusBytes
public import ProverX64V3Clmul.Runtime.Witness.Joint.States.Heap
public import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.PlacedLists
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Heavy

/-!
# A state at the entry of `leaf::prove_balance`, with two threads

**`bus_rows_two`**: on the host `host2` with the one model library (`States/BusCalls.lean`), all premises of the rows C8.02, C8.06 and C8.07 (`FromBalance`) hold together, for a state with a ready pool of two threads. So none of
these rows is true because its premises contradict each other. `bus_rows_say`: each of the three rows then speaks of a run from this state.

`balance_call_two`: the premise on the state, `BalanceCall`, holds at `mB`, for each stack of at most `0x100000` bytes. The layout and the columns are those of the witness of an execution with one step (`Honest`, `BusHonest.lean`), so
the clause `HonestBus` is not assumed.

**The host is a two-thread model**, where the one library is code. The second thread and the ready pool are in the runtime's state, not in this library's answers: no thread is made here. The contracts of a library with one
thread and the library of the thread model can hold on one host only after the step that makes the library abstract. Nothing here uses where the library's code is.

The result is at `0x20201000`, the `ProverState` at `0x20202000`, with a sponge of zeros, an empty proof and no opening. It is no state that a run is shown to reach.

`bytecode_ro` is the clause `bytecodeRo` of `BalanceCall`: the bytecode is in none of the constants, vtables and indexes that `mle_eval_par` and the threads read.
-/

namespace ProverAsm.Witness.BusTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LayoutBuild (wordOf_ws)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Balance (witness_bytecode_length witness_bytecode_zero)

@[expose] public section

/-- The transcript: a sponge of zeros, an empty proof, no opening. -/
def psB : PsArgs := ⟨spongeZ, [], [], ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩⟩

/-- **The arguments.** -/
def argsB (W : Witness) : BalanceArgs := ⟨W.layout, W.cols.toList.map (·.toList), (List.range 210).map colA, InRegions inRegs, psB⟩

/-- **The entry.** -/
def mB (d : DataMem) (W : Witness) : MachineData where
  regs := {
    rsp := 0x20200008, rdi := 0x20201000, rsi := 0x20210000, rdx := ⟨BitVec.ofNat 64 (sidesOf W.layout).1.length⟩, rcx := 0x20211000,
    r8 := ⟨BitVec.ofNat 64 (sidesOf W.layout).2.1.length⟩, r9 := 0x20212000 }
  dmem := d

theorem colsA_eq (W : Witness) : (argsB W).colsA = W.cols := by
  show ((W.cols.toList.map (·.toList)).map List.toArray).toArray = W.cols
  rw [List.map_map, show (List.toArray ∘ fun c : Array K ↦ c.toList) = id from rfl, List.map_id]

/-- What the call writes: the stack arguments, the result, the `ProverState`. -/
def rsB : List (BitVec 64 × Nat) := [(0x20200010#64, 64), (0x20201000#64, 120), (0x20202000#64, 288)]

/-- The vtables of the jobs. -/
abbrev vtB : List (Label × Label) := balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables

/-- What is only read, as `BalancePre` lists it. -/
abbrev roB [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), jumpTableRegion pushTermsJT pushTermsArms, jumpTableRegion accumulateFormJT accumulateFormArms]

end

public section

/-! ## The image's objects -/

theorem tablesB : ∀ t ∈ balanceRodata, t ∈ proveImageAll.tables := by decide +kernel

theorem slotsB : ∀ v ∈ vtB, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel

theorem jumpsB : (pushTermsJT, pushTermsArms) ∈ proveImageAll.jumps ∧ (accumulateFormJT, accumulateFormArms) ∈ proveImageAll.jumps := by decide +kernel

theorem rs_place : ∀ r ∈ rsB, (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∧ (r.1.toNat + r.2 ≤ 0x20100000 ∨ 0x20200008 + 8 ≤ r.1.toNat) := by decide

theorem in_place : ∀ r ∈ inRegs, 0x20210000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide

theorem in_area {q : BitVec 64} (h : InRegions inRegs q) : 0x20210000 ≤ q.toNat ∧ q.toNat < 0x28000000 := by
  obtain ⟨r, hr, hq⟩ := h
  have := in_place r hr
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
  omega

theorem rs_area {q : BitVec 64} (h : InRegions rsB q) : 0x20200010 ≤ q.toNat ∧ q.toNat < 0x20210000 := by
  obtain ⟨r, hr, hq⟩ := h
  have := (by decide : ∀ r ∈ rsB, 0x20200010 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x20210000) r hr
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
  omega

section
variable {W : Witness} {d : DataMem} {S : Nat}

/-! ## The entry's words -/

theorem args_word (hE : ∀ e ∈ esB W, HoldsAt d e.1 e.2.2) (k n : Nat) (hk : k < 9) (hn : (stackWs W)[k]? = some n) (hw : n < 2 ^ 64) : stackArg (mB d W) k = n := by
  have hs : HoldsAt d 0x20200008#64 ((stackWs W).flatMap w) := hE _ List.mem_cons_self
  have hk' : k < (stackWs W).length := hk
  rw [List.getElem?_eq_getElem hk'] at hn
  exact wordOf_ws hs k n hk' rfl (Option.some.inj hn) hw

theorem args_ps (hE : ∀ e ∈ esB W, HoldsAt d e.1 e.2.2) : BitVec.ofNat 64 (stackArg (mB d W) 8) = 0x20202000#64 := by rw [args_word hE 8 0x20202000 (by decide) rfl (by decide)]

theorem side_small (h : Honest W) : (sidesOf W.layout).1.length ≤ 64 ∧ (sidesOf W.layout).2.1.length ≤ 64 ∧ (sidesOf W.layout).2.2.length ≤ 64 :=
  ⟨(sideOk_mem h.side_ok.1).1, (sideOk_mem h.side_ok.2.1).1, (sideOk_mem h.side_ok.2.2).1⟩

/-- **The inputs are in each memory with their bytes.** -/
theorem inputs_at (h : Honest W) (hE : ∀ e ∈ esB W, HoldsAt d e.1 e.2.2) {d' : DataMem} (hI : ∀ e ∈ inB W, HoldsAt d' e.1 e.2.2) : (argsB W).InputsAt (mB d W) d' := by
  obtain ⟨k1, k2, k3⟩ := h.side_ok
  obtain ⟨n1, n2, n3⟩ := side_small h
  obtain ⟨c1, c2⟩ := h.colsL
  obtain ⟨o1, o2, o3⟩ := h.owners
  have at' : ∀ {i : Nat} {e : Ent}, (inB W)[i]? = some e → HoldsAt d' e.1 e.2.2 := fun hi ↦ hI _ (List.mem_of_getElem? hi)
  unfold BalanceArgs.InputsAt
  refine ⟨blocks_at (s := 0) (by decide) k1 (at' (i := 0) rfl) (at' (i := 10) rfl), ?_, blocks_at (s := 1) (by decide) k2 (at' (i := 1) rfl) (at' (i := 11) rfl), ?_,
    blocks_at (s := 2) (by decide) k3 (at' (i := 2) rfl) (at' (i := 12) rfl), args_word hE 1 (sidesOf W.layout).2.2.length (by decide) rfl (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (BitVec.ofNat 64 (sidesOf W.layout).1.length).toNat = (sidesOf W.layout).1.length
    rw [BitVec.toNat_ofNat]; omega
  · show (BitVec.ofNat 64 (sidesOf W.layout).2.1.length).toNat = (sidesOf W.layout).2.1.length
    rw [BitVec.toNat_ofNat]; omega
  · rw [args_word hE 2 0x20219000 (by decide) rfl (by decide)]
    exact cols_at c1 c2 (at' (i := 8) rfl) (at' (i := 13) rfl)
  · rw [args_word hE 3 210 (by decide) rfl (by decide)]; exact c1.symm
  · rw [args_word hE 4 0x2021A000 (by decide) rfl (by decide)]
    exact ⟨by rw [show (argsB W).L.bytecode.length = 32 from h.code_length]; unfold NoWrap; decide, at' (i := 9) rfl⟩
  · rw [args_word hE 5 32 (by decide) rfl (by decide)]; exact h.code_length.symm
  · rw [args_word hE 6 0x20214000 (by decide) rfl (by decide)]
    refine owners_at o1 o2 o3 (at' (i := 3) rfl) fun s hs ↦ ?_
    obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · exact at' (i := 4) rfl
    · exact at' (i := 5) rfl
    · exact at' (i := 6) rfl
  · rw [args_word hE 7 0x20218000 (by decide) rfl (by decide)]
    exact spans_at (at' (i := 7) rfl)

/-- **The inputs' predicates read the inputs' bytes only.** -/
theorem inputs_stable (h : Honest W) (hE : ∀ e ∈ esB W, HoldsAt d e.1 e.2.2) (d' : DataMem) (hd : ∀ p, (argsB W).inputs p → d'.get? p = (mB d W).dmem.get? p) : (argsB W).InputsAt (mB d W) d' :=
  inputs_at h hE fun e he i hi ↦ by
    have hl := h.in_len e he
    have hr : (e.1, e.2.1) ∈ inRegs := by rw [← in_regs W]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
    have hp := in_place _ hr
    dsimp only at hp
    rw [hd _ ⟨_, hr, inRange_ofNat (by dsimp only; omega) (by omega)⟩]
    exact hE e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) i hi

/-- The `ProverState`: 288 zero bytes. -/
theorem ps_bus [Kraken.Labels] {σ : RtState} (hE : ∀ e ∈ esB W, HoldsAt d e.1 e.2.2) (hrc : TranscriptTier.RcAt d) : PsPre σ 0x20202000#64 psB d := by
  have hz : HoldsAt d 0x20202000#64 (List.replicate 288 0) := hE _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have part : ∀ {k n : Nat}, k + n ≤ 288 → HoldsAt d (0x20202000#64 + BitVec.ofNat 64 k) (List.replicate n 0) := fun {k n} h i hi ↦ by
    have hi' : i < n := by rwa [List.length_replicate] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hz (k + i) (by rw [List.length_replicate]; omega), List.getElem_replicate, List.getElem_replicate]
  have word : ∀ {k : Nat}, k + 8 ≤ 288 → ProverAsm.Runtime.WordAt d (0x20202000#64 + BitVec.ofNat 64 k) 8 0 := fun {k} h ↦
    ProverAsm.Witness.TranscriptTier.wordAt8 (w := 0) (by
      rw [show LeanVM.Protocol.KeccakHash.wordBytes 0 = List.replicate 8 0 by decide +kernel]
      exact part h)
  have add : ∀ k j, 0x20202000#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j = 0x20202000#64 + BitVec.ofNat 64 (k + j) := fun k j ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨⟨_, state_zero, ?_⟩, ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, rfl, ?_, ?_⟩, rfl, hrc⟩
  · have := part (k := 0) (n := 240) (by decide)
    rwa [BitVec.add_zero] at this
  · exact word (k := 240) (by decide)
  · rw [add 240 8]; exact word (k := 248) (by decide)
  · rw [add 240 16]; exact word (k := 256) (by decide)
  · exact fun b hb ↦ absurd hb List.not_mem_nil
  · exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  · exact word (k := 264) (by decide)
  · rw [add 264 8]; exact word (k := 272) (by decide)
  · rw [add 264 16]; exact word (k := 280) (by decide)
  · exact fun b hb ↦ absurd hb List.not_mem_nil
  · exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  · show ProverAsm.Statement.TranscriptTier.Disjoint [(0x20202000#64, 288)]
    refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    unfold NoWrap
    decide

/-! ## The clauses on regions -/

theorem stack_bus (hS : S ≤ 0x100000) : StackAt (mB d W) S 0x20100000 0x20200008 := ⟨rfl, by omega, by decide, by decide⟩

/-- No byte of the inputs is on the stack. -/
theorem in_stack (hS : S ≤ 0x100000) {q : BitVec 64} (h : InRegions inRegs q) : ¬ scratchRet (mB d W) S q := fun hq ↦ by
  have := (stack_bus (d := d) (W := W) hS).inside hq
  have := in_area h
  omega

/-- The blocks' slices are in the inputs. -/
theorem blocks_in (h : Honest W) : ∀ r ∈ balanceBlocks (mB d W) (argsB W), 0x20210000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x20213000 := fun r hr ↦ by
  obtain ⟨n1, n2, n3⟩ := side_small h
  have hr : r ∈ [(0x20210000#64, 40 * (sidesOf W.layout).1.length), (0x20211000#64, 40 * (sidesOf W.layout).2.1.length), (0x20212000#64, 40 * (sidesOf W.layout).2.2.length)] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)

variable [Kraken.Labels] [End] {G C : Label → Nat} {σ : RtState} {rt : Runtime}

omit [End] in
theorem ro_read (hF : HostFacts G C) : ∀ r ∈ roB, Read r := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · refine read_index hF (ls := [inTaskTlsIndexLabel, workerIdTlsIndexLabel]) (fun l hl ↦ ?_) r hr
      rcases List.mem_cons.mp hl with rfl | hl
      · exact oodIndex_mem.1
      · obtain rfl := List.mem_singleton.mp hl; exact oodIndex_mem.2
    · exact read_tables hF tablesB r hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact read_obj hF (table_label rc_table) (tables_calm _ rc_table) (by decide)
    · exact read_jump hF jumpsB.1
    · exact read_jump hF jumpsB.2

omit [End] in
/-- Two objects of the image under different labels are apart. -/
theorem objects_apart (hF : HostFacts G C) {x y : Label × Nat} (hx : x.1 ∈ proveLabels ∧ x.2 ≤ 0x4000) (hy : y.1 ∈ proveLabels ∧ y.2 ≤ 0x4000) (hne : x.1 ≠ y.1) : Apart (addrOf x.1) x.2 (addrOf y.1) y.2 :=
  inside_apart (r := (addrOf x.1, x.2)) (r' := (addrOf y.1, y.2)) (windows hF) hx.1 hy.1 hne ⟨_, hF.data _ hx.1, Nat.le_refl _, Nat.add_le_add_left hx.2 _⟩ ⟨_, hF.data _ hy.1, Nat.le_refl _, Nat.add_le_add_left hy.2 _⟩

/-- **What the state is**: the two-thread state with the call's data, for a runtime whose invariant holds. -/
structure At (G C : Label → Nat) (rt : Runtime) (σ : RtState) (d : DataMem) (W : Witness) : Prop where
  facts : HostFacts G C
  threads : ThreadFacts C
  grown : Grown G C σ d []
  inv : rt.Inv σ d
  honest : Honest W
  data : ∀ e ∈ esB W, HoldsAt d e.1 e.2.2

section
variable (A : At G C rt σ d W)
include A

theorem At.calm {q : BitVec 64} (h : InRegions inRegs q) : CalmAt σ q := by
  have := in_area h
  exact A.grown.calm_area A.facts ⟨by omega, by omega⟩

theorem At.regs : HeapRegs σ rsB 0x20100000 0x20200008 :=
  A.grown.regs A.facts (fun r hr ↦ ⟨.inl (rs_place r hr).1, (rs_place r hr).2⟩) (by unfold Apart; decide)

/-- With `IN_TASK`'s byte. -/
theorem At.regionsRo {ts : List (BitVec 64 × Nat)} (hts : ∀ t ∈ ts, Read t) (hS : S ≤ 0x100000) : RegionsRo σ (mB d W) S (rsB ++ [(itT, 1)]) ts := by
  have hs := stack_bus (d := d) (W := W) hS
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := A.grown.regionsRo A.facts A.regs hts hs
  have hi := it_at A.threads
  have hn : NoWrap itT 1 := by unfold NoWrap; omega
  refine ⟨⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨h2, List.pairwise_singleton _ _, fun r hr r' hr' ↦ ?_⟩⟩, h3, fun t ht r hr ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact h1 r hr
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨hs.off hn (.inr (by dsimp only; omega)), fun i hi' ho ↦ ?_, got_free A.facts fun q hq ↦ ?_⟩
      · have e := byte_one (ProverAsm.Runtime.inRange_add (a := itT) hi')
        have ho : σ.own (itT + BitVec.ofNat 64 i) := ho
        rw [e] at ho
        have := own_at (A.grown.own (by omega) ho)
        omega
      · rw [byte_one hq]
        show 4744 ≤ itT.toNat
        omega
  · obtain rfl := List.mem_singleton.mp hr'
    have := (rs_place r hr).1.2
    exact .inl (show r.1.toNat + r.2 ≤ itT.toNat by omega)
  · rcases List.mem_append.mp hr with hr | hr
    · exact h4 t ht r hr
    · obtain rfl := List.mem_singleton.mp hr
      have := (hts t ht).2.1
      exact .inl (show t.1.toNat + t.2 ≤ itT.toNat by omega)

/-- The kinds of the regions that the clauses list. -/
theorem At.kinds {ts : List (BitVec 64 × Nat)} : ∀ r ∈ rsB ++ [(itT, 1)] ++ ts, (∀ q, InRange r.1 r.2 q → CalmAt σ q) ∨ r = (itT, 1) ∨ r ∈ ts := fun r h ↦ by
  rcases List.mem_append.mp h with h | h
  · exact (List.mem_append.mp h).imp (A.regs.calm r) fun h ↦ .inl (List.mem_singleton.mp h)
  · exact .inr (.inr h)

theorem At.in_some {q : BitVec 64} (hq : InRegions inRegs q) : ((mB d W).dmem.get? q).isSome := A.grown.some q (by have := in_area hq; omega)

theorem At.rc : TranscriptTier.RcAt d := ((A.grown.file A.facts).table _ rc_table).1

theorem At.ps : PsPre σ 0x20202000#64 psB d := ps_bus A.data A.rc

theorem At.mapped {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 0x40001000) : Mapped d a n := fun i hi ↦ A.grown.some _ (by
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := a) hi)
  omega)

theorem At.inputsAt : (argsB W).InputsAt (mB d W) (mB d W).dmem := inputs_at A.honest A.data fun e he ↦ A.data e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))

/-- **`prove_balance`'s precondition**, with two threads. -/
theorem balance_pre_two (hS : S ≤ 0x100000) : BalancePre rt S σ 2 pE wE cellW (scW C) (argsB W) (mB d W) := by
  have hF := A.facts
  have hT := A.threads
  have H := A.grown
  have h := A.honest
  have hE := A.data
  have hs := stack_bus (d := d) (W := W) hS
  have hA := A.regs
  have hst := ro_read hF
  have rTab : ∀ r ∈ tableRegions balanceRodata, r ∈ roB := fun r h ↦ List.mem_append_left _ (List.mem_append_right _ h)
  have rRc : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ roB := List.mem_append_right _ List.mem_cons_self
  have sub : ∀ r ∈ (0x20201000#64, 120) :: [(0x20202000#64, 288)], r ∈ rsB := fun r hr ↦ List.mem_cons_of_mem _ hr
  have hro : RegionsRo σ (mB d W) S (rsB ++ [(itT, 1)]) roB := A.regionsRo hst hS
  have low : ∀ r ∈ roB, r.1.toNat + r.2 ≤ 0x5000000 := fun r hr ↦ (hst r hr).2.1
  have hsh : SharedApart σ S pE wE 2 cellW (scW C) (rsB ++ [(itT, 1)] ++ roB) (mB d W) roB := H.shared hF hT rfl A.kinds hst hs
  unfold BalancePre
  dsimp only
  rw [args_ps hE]
  refine ⟨rfl, show (0x20200008#64).toNat % 16 = 8 by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.rtPre hF A.inv rfl hs
  · exact H.ready hF hT
  · exact A.mapped (a := 0x20201000#64) (by decide)
  · exact A.mapped (a := 0x20200010#64) (by decide)
  · exact A.inputsAt
  · exact inputs_stable h hE
  · exact witness_bytecode_length h.witness
  · exact witness_bytecode_zero h.witness
  · rw [show (argsB W).cols.length = 210 from h.colsL.1]; decide
  · exact A.ps
  · refine ⟨H.tables hF rfl hs tablesB, fun q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩ ↦ ?_⟩
    have h1 := low r (rTab r hr)
    have h3 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    have h2 := rs_area ⟨r', sub r' hr', hq'⟩
    omega
  · exact fun v hv ↦ H.slot hF (v := (v.1, vtableCall, v.2)) (slotsB v hv)
  · exact ⟨fun r hr ↦ hro.1.1 r (List.mem_append_left _ (sub r hr)),
      (by unfold Apart; decide : [(0x20201000#64, 120), (0x20202000#64, 288)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)⟩
  · exact scratchPre (σ := σ) hT fun r hr ↦ .inl (hA.calm r (sub r hr))
  · refine ⟨hs.low_off (panic_low hF).1, fun q hq ⟨r, hr, hin⟩ ↦ ?_⟩
    obtain ⟨r0, h0, hq⟩ := hq
    obtain rfl := List.mem_singleton.mp h0
    refine (hsh.2.2.2.1 q (.inl (.inr (.inr (.inr (.inr hq)))))).2.2.2 ?_
    rcases List.mem_append.mp hr with hr | hr
    · refine ⟨r, List.mem_append_right _ ?_, hin⟩
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ (List.mem_append_left _ (sub r hr))
        · exact List.mem_append_right _ (rTab r hr)
      · obtain rfl := List.mem_singleton.mp hr
        exact List.mem_append_right _ rRc
    · exact ⟨r, List.mem_append_left _ hr, hin⟩
  · refine H.rodata rfl fun r hr ↦ ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact low r (rTab r hr)
    · simp only [busShared, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (panic_low hF).1
      · exact low _ rRc
  · exact hro
  · exact H.rodata rfl low
  · exact scratchPre (σ := σ) hT fun r hr ↦ (A.kinds r hr).imp_right (Or.imp_right (hst r))
  · exact fun _ h ↦ hs.scratch hF hT h
  · exact hsh
  · exact H.index hF oodIndex_mem.1
  · exact H.index hF oodIndex_mem.2
  · exact H.inTask hF hT
  · exact H.jump hF jumpsB.1
  · exact H.jump hF jumpsB.2
  · refine fun q hq ↦ ⟨fun ⟨r, hr, hq'⟩ ↦ ?_, (A.calm hq).2.1, fun hr ↦ (A.calm hq).1 (scratch_busy hT hr), fun hr ↦ ?_, A.in_some hq⟩
    · have h1 := rs_area ⟨r, sub r hr, hq'⟩
      have h2 := in_area hq
      omega
    · exact in_stack hS hq (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _))

/-- **What the code before the samples takes.** -/
theorem balance_inputs_two (hS : S ≤ 0x100000) : BalanceInputs rt S σ (argsB W) (mB d W) := by
  have hF := A.facts
  have H := A.grown
  have h := A.honest
  have hE := A.data
  have hs := stack_bus (d := d) (W := W) hS
  have ers : preRs (mB d W) (argsB W) = rsB := by unfold preRs; rw [args_ps hE]; rfl
  obtain ⟨n1, n2, n3⟩ := side_small h
  exact {
    df := rfl
    align := show (0x20200008#64).toNat % 16 = 8 by decide
    rt := ProverAsm.Contract.Bus.Balance.loose_pre (H.rtPre hF A.inv rfl hs)
    result := A.mapped (a := 0x20201000#64) (by decide)
    top := show (0x20200008#64).toNat + 72 ≤ 2 ^ 64 by decide
    args := A.mapped (a := 0x20200010#64) (by decide)
    ps := by rw [args_ps hE]; exact A.ps
    regions := by
      rw [ers]
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := H.regionsRo hF A.regs (ts := [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (fun t ht ↦ by obtain rfl := List.mem_singleton.mp ht; exact ro_read hF _ (List.mem_append_right _ List.mem_cons_self)) hs
      exact ⟨fun r hr ↦ (List.mem_append.mp hr).elim (r1 r) (r3 r), List.pairwise_append.mpr ⟨r2, List.pairwise_singleton _ _, fun r hr t ht ↦ Or.symm (r4 t ht r hr)⟩⟩
    inputsAt := A.inputsAt
    stable := inputs_stable h hE
    bounded := h.bounded
    len := witness_bytecode_length h.witness
    columns := by rw [show (argsB W).cols.length = 210 from h.colsL.1]; decide
    built := by rw [show (argsB W).cols.length = 210 from h.colsL.1]; exact h.built
    tables := H.tables hF rfl hs tablesB
    regionsRo := by
      rw [ers]
      have hb := blocks_in (d := d) h
      refine H.regionsRo hF (H.regs (lo := 0x20100000) (R := 0x20200008) hF (fun r hr ↦ ?_) (List.pairwise_append.mpr ⟨A.regs.apart, ?_, fun r hr r' hr' ↦ ?_⟩)) (read_tables hF tablesB) hs
      · rcases List.mem_append.mp hr with hr | hr
        · exact ⟨.inl (rs_place r hr).1, (rs_place r hr).2⟩
        · have := hb r hr
          exact ⟨.inl ⟨by omega, by omega⟩, .inr (by omega)⟩
      · show List.Pairwise _ [(0x20210000#64, 40 * (sidesOf W.layout).1.length), (0x20211000#64, 40 * (sidesOf W.layout).2.1.length), (0x20212000#64, 40 * (sidesOf W.layout).2.2.length)]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true, Apart, BitVec.toNat_ofNat]
        omega
      · have h1 := (by decide : ∀ r ∈ rsB, r.1.toNat + r.2 ≤ 0x20210000) r hr
        have := hb r' hr'
        exact .inl (by omega)
    pools := by
      have hn : ProverAsm.Contract.Bus.Balance.balancePools.Pairwise fun s t ↦ s.1 ≠ t.1 ∧ s.2.length ≤ 0x4000 ∧ t.2.length ≤ 0x4000 := by decide +kernel
      refine hn.imp_of_mem fun {s t} hs ht h ↦ ?_
      have ls : s.1 ∈ proveLabels := table_label (tablesB s (stackPools_mem s hs))
      have lt : t.1 ∈ proveLabels := table_label (tablesB t (stackPools_mem t ht))
      obtain ⟨e, -, -⟩ := part_at hF ls (o := 0) (n := 0) (by decide)
      obtain ⟨e', -, -⟩ := part_at hF lt (o := 0) (n := 0) (by decide)
      rw [BitVec.add_zero] at e e'
      have := ProverAsm.Witness.ImageWindows.idxAddr_apart ls lt h.1
      unfold Apart
      omega
    spansWrap := by rw [args_word hE 7 0x20218000 (by decide) rfl (by decide)]; unfold NoWrap; decide
    ownersWrap := by rw [args_word hE 6 0x20214000 (by decide) rfl (by decide)]; unfold NoWrap; decide
    apart := fun q hq ↦ ⟨fun hr ↦ by
      rw [ers] at hr
      have := rs_area hr
      have := in_area hq
      omega, (A.calm hq).2.1, in_stack hS hq, A.in_some hq⟩ }

/-- Bytes below the threads' block that no dispatch and no thread uses stay across a dispatch. -/
theorem At.off {p : BitVec 64 → Prop} (hp : ∀ q, p q → ¬ Busy q ∧ q.toNat < 0x28000000) : ThreadsOff σ 2 pE wE tbP cellW (scW C) p (mB d W).dmem := fun q hq ↦ by
  obtain ⟨h1, h2⟩ := hp q hq
  refine ⟨fun hx ↦ h1 (A.grown.busy A.facts A.threads hx), fun he ↦ ?_⟩
  have hi := it_at A.threads
  rw [show itT = tbP + addrOf inTaskDtpoffLabel from congrArg (· + addrOf inTaskDtpoffLabel) tb_eq.symm] at hi
  rw [he] at h2
  omega

/-- The bytecode's slice is in none of the constants, vtables and `tls_index`es that `mle_eval_par` and the threads read. -/
theorem bytecode_ro : ∀ q, InRange (BitVec.ofNat 64 (stackArg (mB d W) 4)) (8 * (argsB W).L.bytecode.length) q →
    ¬ InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))) q ∧ ¬ ThreadRo q := fun q hq ↦ by
  rw [args_word A.data 4 0x2021A000 (by decide) rfl (by decide), show (argsB W).L.bytecode.length = 32 from A.honest.code_length] at hq
  have hq := rgN (A := 0x2021A000) (n := 8 * 32) hq (by decide)
  refine ⟨fun ⟨r, hr, hx⟩ ↦ ?_, free_ro A.facts (.inl ⟨by omega, by omega⟩)⟩
  have st : Read r := by
    rcases List.mem_append.mp hr with hr | hr
    · exact ro_read A.facts r (List.mem_append_left _ hr)
    · refine read_vtables A.facts (fun v hv ↦ slotsB v ?_) r hr
      simp only [List.mem_append] at hv ⊢
      tauto
  have h1 := st.2.1
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hx
  omega

/-- **The entry of `prove_balance`, with two threads.** -/
theorem balance_call_two (hS : S ≤ 0x100000) : BalanceCall rt S σ 2 pE wE tbP cellW (scW C) (argsB W) (mB d W) := by
  have hF := A.facts
  have hT := A.threads
  have hs := stack_bus (d := d) (W := W) hS
  have hvt := read_vtables hF slotsB
  exact {
    pre := balance_pre_two A hS
    inputs := balance_inputs_two A hS
    tbs := tb_eq.symm
    honest := ⟨_, _, _, W, A.honest.witness, rfl, colsA_eq W⟩
    vtables := by
      rw [args_ps A.data]
      unfold VtablesOff
      exact ⟨A.grown.regionsRo hF A.regs hvt hs, A.grown.rodata rfl fun r hr ↦ (hvt r hr).2.1, scratchPre (σ := σ) hT fun r hr ↦ .inr (.inr (hvt r hr))⟩
    threads := by unfold FewThreads; decide
    proof := show 0 < 2 ^ 32 by decide
    inputsOff := A.off fun q hq ↦ ⟨(A.calm hq).1, (in_area hq).2⟩
    inputsGot := fun q hq ↦ got_free hF fun q' hq' ↦ by
      rw [byte_one hq']
      have := in_area hq
      omega
    vtablesOff := A.off fun q ⟨r, hr, hq⟩ ↦ ⟨(hvt r hr).2.2.2 q hq, by
      have h1 := (hvt r hr).2.1
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega⟩
    bytecode := by rw [args_word A.data 4 0x2021A000 (by decide) rfl (by decide)]; decide
    bytecodeRo := bytecode_ro A
    hole := fun q hq ↦ by
      have hq : 2 ^ 62 ≤ q.toNat := hq.1
      rw [show (mB d W).dmem.get? q = none from A.grown.none (by omega)]
      rfl
    rcOff := objects_apart (x := (inTaskTlsIndexLabel, 16)) (y := (_, ProverAsm.Statement.TranscriptTier.rcSize)) hF ⟨tls_label oodIndex_mem.1, by decide⟩ ⟨table_label rc_table, by decide⟩ (by decide +kernel) }

/-! ## The second worker -/

/-- **The second worker is there**: the topology has two threads, the pool is set up, and the second thread exists. -/
theorem worker_there : TopologyAt 2 (mB d W).dmem ∧ PoolPre pE wE 2 ((scW C).tbs 0 + addrOf inTaskDtpoffLabel) cellW σ (mB d W).dmem ∧ σ.tls 1 ≠ 0 := by
  obtain ⟨h1, -, -, h2, -⟩ := A.grown.ready A.facts A.threads
  exact ⟨h1.1, h1.2.1 (Nat.le_refl _), (h2 (Nat.le_refl _)).2.1 1 (by decide) (by decide)⟩

end

/-- **There is such a state**, for the model library that owns the hole. -/
theorem at_exists (hF : HostFacts G C) (hT : ThreadFacts C) : ∃ σ d W, At G C ProverAsm.Witness.States.holeLib σ d W := by
  obtain ⟨W, h⟩ := honest_exists
  obtain ⟨σ, d, H, hi, hd⟩ := grown hF (ns := []) (es := esB W) (fun _ h ↦ absurd h List.not_mem_nil) (by decide) h.es_len (es_lay W) fun e he ↦ .inl (es_area W e he)
  have hole : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  exact ⟨σ.addOwn InHole, d, W, hF, hT, H.addOwn hole, ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hole q hq)⟩, h, hd⟩

end

end

/-! ## On the host -/

public section

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Witness.States (holeLib workerStack busCalls_two)

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The offset of `SCRATCH` on the host. -/
@[expose] def offH : Nat := startOf cellsAt scratchDtpoffLabel

theorem balance_placed : ∃ k, Placed balanceCode k :=
  PlacedLists.list_of (fun _ h ↦ placed2 h) (ProverX64V3Clmul.Bus.LeafProveBalance.entryLabel, ProverX64V3Clmul.Bus.LeafProveBalance.code)
    (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.busFns, List.mem_of_getElem? (i := 0) rfl, List.mem_of_getElem? (i := 73) rfl⟩)

/-- **All premises of the rows C8.02, C8.06 and C8.07 hold together**, with a ready pool of two threads whose second worker is there. -/
theorem bus_rows_two : BusCalls holeLib holeLib.budget workerStack tbP cellW offH ∧ HoleOff holeLib ∧ ∃ k S σ pool wp sc a m, Placed balanceCode k ∧ busStack holeLib.budget ≤ S ∧ sc.off = offH ∧
    BalanceCall holeLib S σ 2 pool wp tbP cellW sc a m ∧ (TopologyAt 2 m.dmem ∧ PoolPre pool wp 2 (sc.tbs 0 + addrOf inTaskDtpoffLabel) cellW σ m.dmem ∧ σ.tls 1 ≠ 0) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, d, W, A⟩ := at_exists hostFacts2 ProverAsm.Witness.ColdFill.threads2
  obtain ⟨k, hk⟩ := balance_placed
  exact ⟨busCalls_two offH, ProverAsm.Witness.States.holeOff_lib, k, 0x100000, σ, pE, wE, _, argsB W, mB d W, hk, by decide, rfl, balance_call_two A (Nat.le_refl _), worker_there A⟩

/-- **Each of the three rows speaks of a run**: for each cut that a row of `prove_balance` names (`LeavesAtProductsCall`, `DecompositionLoop` and `BytecodeShareReturn` are such rows), there is a state with two threads
from which the run comes to the cut or to a refused allocation. -/
theorem bus_rows_say {Cut : (k S : Nat) → (σ : RtState) → (T : Nat) → (pool wp : BitVec 64) → (sc : Scratches) → (a : BalanceArgs) → (m0 : MachineData) → MachineState → Prop}
    (h : FromBalance holeLib holeLib.budget workerStack tbP cellW offH Cut) : ∃ k S σ pool wp sc a m0,
      Eventually (step1 Host.exe) (fun st ↦ Cut k S σ 2 pool wp sc a m0 st ∨ BalanceRefused k ⟨m0, Kraken.label! proveBalanceLabel⟩ st) ⟨m0, Kraken.label! proveBalanceLabel⟩ := by
  obtain ⟨hB, -, k, S, σ, pool, wp, sc, a, m, h1, h2, h3, h4, -⟩ := bus_rows_two
  exact ⟨k, S, σ, pool, wp, sc, a, m, h hB k h1 S σ 2 pool wp sc a m h2 rfl h3 h4⟩

end

#guard_axioms balance_call_two
#guard_axioms bus_rows_two
#guard_axioms bus_rows_say

end ProverAsm.Witness.BusTwo

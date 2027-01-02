import ProverX64V3Clmul.Runtime.Witness.Joint.States.Heap
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Witness.BusEntry
import ProverAsm.Heavy

/-!
# `table_sumcheck::prove` with two threads

**`table_two`**: on `ColdLib.host2` with the one model library `States.holeLib`, all premises of a row of `table_sumcheck::prove` (`FromTable`) hold together at one state. So they hold for the rounds (`TableRoundLoop`) and for
the return (`TableReturn`), which have the same entry. `table_two_runs` applies any such row there.

The pool has two threads, and the second one has not started. The six tables have the heights `4, 3, 2, 1, 0, 0`, two columns each, and the summand `1 + col₀ + col₁ + col₀·col₁`; each scalar and each word is `1`. So there are four
rounds, and a table starts at each of them. The proof has 56 bytes. The proof, the inputs, the point, the coefficients and the products are in live blocks that the model library gave out (`Heap.lean`).

**What the host is**: a model for two threads where the one C library is code. The second thread is in the runtime's state and the pool is ready (`T = 2`); the library's own `pthread_create` refuses. The contracts of one thread and the
library of the threads' model are not joined here. Nothing uses where the library's code is.

**What it does not show**: that a run comes to this state, and that the sums are true of the tables.
-/

namespace ProverAsm.Witness.TableTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Witness.BusEntry (inBytes es tableInputAt_of holdsAt_append length_w HdrOk)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Prove.Cut
open ProverAsm.Witness.TwoState hiding esT rsT
open ProverAsm.Witness.HeapState
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

/-! ## The call's data -/

/-- The height of table `i`. -/
def tauT (i : Nat) : Nat := 4 - i

/-- A column of table `i`. -/
def colT (i : Nat) : List K := List.replicate (2 ^ tauT i) 1

/-- Table `i`. -/
def tabT (i : Nat) : TableInputData := ⟨tauT i, [colT i, colT i], [1, 1], [(0, 1, 1)], 1⟩

/-- Where the slice and the columns of table `i` are. -/
def atT (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x20010000 + 0x1000 * i)

/-- The blocks of table `i`'s coefficients and products. -/
def coT (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x10000830 + 0x80 * i)
def prT (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x10000870 + 0x80 * i)

/-- The blocks of the proof, the inputs and the point. -/
abbrev pfA : BitVec 64 := 0x10000520#64
abbrev inA : BitVec 64 := 0x10000570#64
abbrev ptA : BitVec 64 := 0x100007C0#64

def sizesT : List Nat := [64, 576, 96] ++ (List.range 6).flatMap fun _ ↦ [48, 40]

/-- **The call's heap blocks.** -/
def blocksT : List (BitVec 64 × Nat) := [(pfA, 64), (inA, 576), (ptA, 96)] ++ (List.range 6).flatMap fun i ↦ [(coT i, 48), (prT i, 40)]

def bufsT (i : Nat) : TableInputBufs := ⟨coT i, prT i, off (atT i) 0x200, [off (atT i) 0x300, off (atT i) 0x400]⟩

/-- The bytes of table `i`: its input, its coefficients, its product, its slice, its columns. -/
def tabEnts (i : Nat) : List Ent := [
  (off inA (tableInputBytes * i), 96, inBytes (bufsT i) (tabT i)), (coT i, 48, es (tabT i).coeffs),
  (prT i, 40, Commit.w 0 ++ Commit.w 1 ++ (1 : E).toBytes),
  (off (atT i) 0x200, 32, Commit.w (off (atT i) 0x300).toNat ++ Commit.w (2 ^ tauT i) ++ Commit.w (off (atT i) 0x400).toNat ++ Commit.w (2 ^ tauT i)),
  (off (atT i) 0x300, 8 * 2 ^ tauT i, (colT i).flatMap K.toBytes), (off (atT i) 0x400, 8 * 2 ^ tauT i, (colT i).flatMap K.toBytes)]

/-- The proof so far. -/
def proofT : List UInt8 := List.replicate 56 1

/-- The point, the `ProverState`, the proof, and the tables. -/
def esT : List Ent := [
  (ptA, 96, es (List.replicate 4 1)), (0x20004000#64, 240, List.replicate 240 0), (0x200040F0#64, 8, Commit.w 64),
  (0x200040F8#64, 8, Commit.w 0x10000520), (0x20004100#64, 8, Commit.w 56), (0x20004108#64, 8, Commit.w 0), (0x20004110#64, 8, Commit.w 8),
  (0x20004118#64, 8, Commit.w 0), (pfA, 56, proofT)] ++ (List.range 6).flatMap tabEnts

/-- The arguments' regions: the result, the `ProverState`, the proof's block, the inputs, the point, the tables' data. -/
def rsT : List (BitVec 64 × Nat) := [(0x20001000#64, 24), (0x20004000#64, 288), (pfA, 64), (inA, 576), (ptA, 96)] ++
  (List.range 6).flatMap fun i ↦ [(coT i, 48), (prT i, 40), (off (atT i) 0x200, 32), (off (atT i) 0x300, 8 * 2 ^ tauT i), (off (atT i) 0x400, 8 * 2 ^ tauT i)]

/-- The transcript. -/
def psT : PsArgs := ⟨spongeZ, proofT, [], ⟨⟨64, pfA⟩, ⟨0, 8⟩, []⟩⟩

/-- **The arguments.** -/
def argsT : TableArgs := ⟨(List.range 6).map tabT, (List.range 6).map bufsT, List.replicate 4 1, psT⟩

/-- **The entry.** -/
def mTab (d : DataMem) : MachineData where
  regs := { rsp := 0x20200008, rdi := 0x20001000, rsi := 0x10000570, rdx := 0x100007C0, rcx := 4, r8 := 0x20004000 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- What no code writes, as `TablePre` lists it. -/
abbrev roT [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions tableRodata ++ vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

theorem blocks_eq : blocksAt bump0 sizesT = blocksT := by heavy_decide

theorem ents_ok : (∀ e ∈ esT, e.2.2.length = e.2.1) ∧ Commit.LayOk (esT.map fun e ↦ (e.1, e.2.1)) := by heavy_decide

theorem ents_place : ∀ e ∈ esT, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨ ∃ b ∈ blocksT, Within (e.1, e.2.1) b := by
  unfold Within
  decide +kernel

theorem tab_place : ∀ r ∈ rsT, ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocksT, Within r b) ∧
    (r.1.toNat + r.2 ≤ 0x20100000 ∨ 0x20200008 + 8 ≤ r.1.toNat) := by
  unfold Within
  decide +kernel

theorem tab_apart : rsT.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide +kernel

theorem stack_tab {S : Nat} {d : DataMem} (hS : S ≤ 0x100008) : StackAt (mTab d) S 0x20100000 0x20200008 := ⟨rfl, by omega, by decide, by decide⟩

/-- The buffers' addresses are aligned, and no region wraps around. -/
theorem tab_addr : ∀ i < 6, (HdrOk 2 (coT i) 2 ∧ HdrOk 1 (prT i) 1) ∧ (off (atT i) 0x200 ≠ 0 ∧ (off (atT i) 0x200).toNat % 8 = 0) ∧
    (off (atT i) 0x300 ≠ 0 ∧ (off (atT i) 0x300).toNat % 8 = 0) ∧ (off (atT i) 0x400 ≠ 0 ∧ (off (atT i) 0x400).toNat % 8 = 0) ∧ (off (atT i) 0x400).toNat + 128 ≤ 2 ^ 64 ∧
    (coT i).toNat + 48 ≤ 2 ^ 64 ∧ (off (atT i) 0x300).toNat + 128 ≤ 2 ^ 64 ∧ (off (atT i) 0x200).toNat + 32 ≤ 2 ^ 64 ∧ (prT i).toNat + 40 ≤ 2 ^ 64 := by
  heavy_decide

theorem tableTables_mem : ∀ t ∈ tableRodata, t ∈ proveImageAll.tables := fun t ht => by
  refine List.mem_append_right _ ?_
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

theorem tableSlots : ∀ v ∈ tableVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by heavy_decide

theorem tab_shape : ∀ t ∈ argsT.ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
    ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length := fun t ht => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  refine ⟨show 4 - i ≤ 61 by omega, rfl, fun c hc => ?_, fun p hp => ?_⟩
  · have : c = colT i := by simpa [tabT] using hc
    rw [this]
    exact List.length_replicate
  · obtain rfl := List.mem_singleton.mp hp
    exact ⟨show 0 < 2 by decide, show 1 < 2 by decide⟩

theorem tab_cols : ∀ t ∈ argsT.ts, t.cols ≠ [] ∧ t.cols.length < 2 ^ 52 := fun t ht => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  exact ⟨List.cons_ne_nil _ _, show 2 < 2 ^ 52 by decide⟩

theorem tab_n : argsT.n = 4 := rfl

section
variable [Host] {G C : Label → Nat} {S : Nat} {σ : RtState} {d : DataMem}

theorem tab_still (hF : HostFacts G C) : ∀ r ∈ roT, Read r := fun r h => by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · refine read_index hF (ls := [inTaskTlsIndexLabel, workerIdTlsIndexLabel]) (fun l hl => ?_) r h
        rcases List.mem_cons.mp hl with rfl | hl
        · exact oodIndex_mem.1
        · obtain rfl := List.mem_singleton.mp hl
          exact oodIndex_mem.2
      · exact read_tables hF tableTables_mem r h
    · exact read_vtables hF tableSlots r h
  · obtain rfl := List.mem_singleton.mp h
    exact read_obj hF (table_label rc_table) (tables_calm _ rc_table) (by decide)

section
variable (hd : ∀ e ∈ esT, HoldsAt d e.1 e.2.2)
include hd

omit [Host] in
theorem word_tab {a : BitVec 64} {v : Nat} (h : (a, 8, Commit.w v) ∈ esT) (hv : v < 2 ^ 64) : ProverAsm.Runtime.WordAt d a 8 v := by
  have := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat v) (hd _ h)
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at this

omit [Host] in
/-- Table `i`'s input, with its data. -/
theorem input_tab {i : Nat} (hi : i < 6) : TableInputAt d (off inA (tableInputBytes * i)) (bufsT i) (tabT i) := by
  obtain ⟨⟨h1, h2⟩, ⟨s0, s8⟩, ⟨c0, c8⟩, ⟨d0, d8⟩, n4, n0, n3, n2, n1⟩ := tab_addr i hi
  have hold : ∀ {e : Ent}, e ∈ tabEnts i → HoldsAt d e.1 e.2.2 := fun h =>
    hd _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩))
  have g0 := hold (List.mem_of_getElem? (i := 0) rfl)
  have g1 := hold (List.mem_of_getElem? (i := 1) rfl)
  have g2 := hold (List.mem_of_getElem? (i := 2) rfl)
  have g3 := hold (List.mem_of_getElem? (i := 3) rfl)
  have g4 := hold (List.mem_of_getElem? (i := 4) rfl)
  have g5 := hold (List.mem_of_getElem? (i := 5) rfl)
  have hp : 2 ^ tauT i ≤ 16 := Nat.pow_le_pow_right (by decide) (show 4 - i ≤ 4 by omega)
  have hl : (colT i).length = 2 ^ tauT i := List.length_replicate
  dsimp only at g0 g1 g2 g3 g4 g5
  obtain ⟨p12, p3⟩ := holdsAt_append g2
  obtain ⟨p1, p2⟩ := holdsAt_append p12
  obtain ⟨q123, q4⟩ := holdsAt_append g3
  obtain ⟨q12, q3⟩ := holdsAt_append q123
  obtain ⟨q1, q2⟩ := holdsAt_append q12
  simp only [List.length_append, length_w, Nat.reduceAdd] at p2 p3 q2 q3 q4
  have zero : ∀ {a : BitVec 64} {bs : List UInt8}, HoldsAt d a bs → HoldsAt d (a + 0#64) bs := fun h => by
    rw [BitVec.add_zero]
    exact h
  refine tableInputAt_of g0 h1 h2 ⟨by unfold NoWrap; show (coT i).toNat + 24 * 2 ≤ _; omega, g1⟩
    ⟨n1, fun j hj => ?_⟩ ⟨s0, s8⟩ (show 2 < 2 ^ 64 by decide) (show 4 - i < 2 ^ 64 by omega) ⟨n2, rfl, fun j hj => ?_⟩
  · have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    exact ⟨⟨show 0 < 2 ^ 64 by decide, zero p1⟩, ⟨show 1 < 2 ^ 64 by decide, p2⟩, p3⟩
  · have hj : j < 2 := hj
    have col : ∀ {a : BitVec 64}, a.toNat + 128 ≤ 2 ^ 64 → HoldsAt d a ((colT i).flatMap K.toBytes) → KsAt d a (colT i) :=
      fun h h' => ⟨by unfold NoWrap; rw [hl]; omega, h'⟩
    have len : ∀ {a : BitVec 64}, HoldsAt d a (Commit.w (2 ^ tauT i)) → UsizeAt d a (colT i).length := fun h => by
      rw [hl]
      exact ⟨by omega, h⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨⟨(off (atT i) 0x300).isLt, zero q1⟩, len q2, c0, c8, col n3 g4⟩
    · exact ⟨⟨(off (atT i) 0x400).isLt, q3⟩, len q4, d0, d8, col n4 g5⟩

end

variable [End] (H : Grown G C σ d blocksT) (hd : ∀ e ∈ esT, HoldsAt d e.1 e.2.2)
include H

theorem tab_regs (hF : HostFacts G C) : HeapRegs σ rsT 0x20100000 0x20200008 := H.regs hF tab_place tab_apart

/-- **`RegionsRo`**, with `IN_TASK`'s byte. -/
theorem tab_regions (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100008) : RegionsRo σ (mTab d) S (rsT ++ [(itT, 1)]) roT := by
  have hs : StackAt (mTab d) S 0x20100000 0x20200008 := stack_tab hS
  have hr := tab_regs H hF
  have hi := it_at hT
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := H.regionsRo hF hr (tab_still hF) hs
  refine ⟨⟨fun r h => ?_, List.pairwise_append.mpr ⟨h2, List.pairwise_singleton _ _, fun r h r' h' => ?_⟩⟩, h3, fun t ht r h => ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact h1 r h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨hs.off (by unfold NoWrap; dsimp only; omega) (.inr (by dsimp only; omega)), fun i h ho => ?_, got_free hF fun q hq => ?_⟩
    · have e := byte_one (ProverAsm.Runtime.inRange_add (a := itT) h)
      unfold off at ho
      rw [e] at ho
      have := own_at (H.own (by omega) ho)
      omega
    · obtain rfl : q = itT := byte_one hq
      omega
  · obtain rfl := List.mem_singleton.mp h'
    have := (hr.place r h).2.1
    exact .inl (show r.1.toNat + r.2 ≤ itT.toNat by omega)
  · rcases List.mem_append.mp h with h | h
    · exact h4 t ht r h
    obtain rfl := List.mem_singleton.mp h
    have := (tab_still hF t ht).2.1
    exact .inl (show t.1.toNat + t.2 ≤ itT.toNat by omega)

include hd

/-- The `ProverState`. -/
theorem ps_tab (hF : HostFacts G C) : PsPre σ 0x20004000#64 psT d := by
  have hb : (pfA, 64) ∈ σ.live := (H.live _).2 (.inl List.mem_cons_self)
  refine ⟨⟨⟨_, state_zero, hd (0x20004000#64, 240, List.replicate 240 0) (List.mem_of_getElem? (i := 1) rfl)⟩,
    ⟨⟨word_tab hd (a := 0x200040F0#64) (v := 64) (List.mem_of_getElem? (i := 2) rfl) (by decide),
      word_tab hd (a := 0x200040F8#64) (v := 0x10000520) (List.mem_of_getElem? (i := 3) rfl) (by decide),
      word_tab hd (a := 0x20004100#64) (v := 56) (List.mem_of_getElem? (i := 4) rfl) (by decide), show 56 ≤ 64 by decide⟩, fun b h => ?_,
      hd (pfA, 56, proofT) (List.mem_of_getElem? (i := 8) rfl)⟩,
    ⟨word_tab hd (a := 0x20004108#64) (v := 0) (List.mem_of_getElem? (i := 5) rfl) (by decide), word_tab hd (a := 0x20004110#64) (v := 8) (List.mem_of_getElem? (i := 6) rfl) (by decide),
      word_tab hd (a := 0x20004118#64) (v := 0) (List.mem_of_getElem? (i := 7) rfl) (by decide), Nat.zero_le _⟩,
    fun b hb => absurd hb List.not_mem_nil, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩, rfl, ((H.file hF).table _ rc_table).1⟩
  · have h : b ∈ [(pfA, 64)] := h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hb, (H.apart.2.2 _ hb).1, by unfold NoWrap; decide⟩
  · show ProverAsm.Statement.TranscriptTier.Disjoint [(0x20004000#64, 288), (pfA, 64)]
    refine ⟨?_, ?_⟩
    · unfold NoWrap
      decide
    · unfold Apart
      decide

/-- **`table_sumcheck::prove`'s precondition holds at `mTab`**, with two threads and `S` bytes of stack, for each runtime whose invariant holds there. -/
theorem table_pre_two {rt : Runtime} (hi : rt.Inv σ d) (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100008) : TablePre rt S σ 2 pE wE cellW (scW C) argsT (mTab d) := by
  have hm : (mTab d).dmem = d := rfl
  have hs : StackAt (mTab d) S 0x20100000 0x20200008 := stack_tab hS
  have hr := tab_regs H hF
  have hst := tab_still hF
  have htab : TablesAt (mTab d) S tableRodata := H.tables hF hm hs tableTables_mem
  have hreg : argsT.regions (mTab d) = rsT := rfl
  have sh := H.shared (L := rsT) (ts := []) hF hT hm (fun r h => .inl (hr.calm r h)) (fun _ h => absurd h List.not_mem_nil) hs
  have rTab : ∀ r ∈ tableRegions tableRodata, r ∈ roT := fun r h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have kinds : ∀ r ∈ rsT ++ [(itT, 1)] ++ roT, (∀ q, InRange r.1 r.2 q → CalmAt σ q) ∨ r = (itT, 1) ∨ r ∈ roT := fun r h => by
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).imp (hr.calm r) fun h => .inl (List.mem_singleton.mp h)
    · exact .inr (.inr h)
  unfold TablePre
  dsimp only
  rw [hreg]
  refine ⟨rfl, show (0x20200008#64).toNat % 16 = 8 by decide, H.rtPre hF hi hm hs, H.ready hF hT, fun i hi => H.some _ ?_, rfl, rfl, fun i hi => ?_,
    tab_shape, tab_cols, rfl, ⟨show ptA.toNat + 24 * 4 ≤ 2 ^ 64 by decide, hd (ptA, 96, es (List.replicate 4 1)) (List.mem_of_getElem? (i := 0) rfl)⟩, Nat.le_of_eq tab_n, ps_tab H hd hF,
    ⟨htab, fun q ⟨r, hr0, hq⟩ ⟨r', hr', hq'⟩ => ?_⟩, fun v hv => H.slot hF (v := (v.1, vtableCall, v.2)) (tableSlots v hv),
    ⟨hs.low_off (panic_low hF).1, fun q ⟨r0, h0, hq⟩ ⟨r, h, hin⟩ => ?_⟩, H.rodata hm fun r h => ?_, tab_regions H hF hT hS, scratchPre hT fun r h => (kinds r h).imp_right (Or.imp_right (hst r)),
    fun _ h ↦ hs.scratch hF hT h, H.shared hF hT hm kinds hst hs, H.index hF oodIndex_mem.1, H.index hF oodIndex_mem.2, H.inTask hF hT⟩
  · have := (NativeRustcX64.Sym.inRange_iff (by decide : (0x20001000#64).toNat + 24 ≤ 2 ^ 64)).mp (ProverAsm.Runtime.inRange_add (a := 0x20001000#64) hi)
    have e : (0x20001000#64).toNat = 0x20001000 := rfl
    show (0x20001000#64 + BitVec.ofNat 64 i).toNat < _
    omega
  · have e1 : argsT.bufs.getD i default = bufsT i := by simp [argsT, hi]
    have e2 : argsT.ts.getD i default = tabT i := by simp [argsT, hi]
    rw [e1, e2]
    exact input_tab hd hi
  · have h0 := (hst r (rTab r hr0)).2.1
    have h1 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    have h2 := (hr.calm r' hr' q hq').2.2.1
    omega
  · obtain rfl := List.mem_singleton.mp h0
    exact (sh.2.2.2.1 q (.inl (.inr (.inr (.inr (.inr hq)))))).2.2.2 ⟨r, List.mem_append.mpr (List.mem_append.mp h).symm, hin⟩
  · have low : ∀ r ∈ roT, r.1.toNat + r.2 ≤ 0x5000000 := fun r h => (hst r h).2.1
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact low r (rTab r h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact (panic_low hF).1
          · exact low r (List.mem_append_right _ h)
      · exact low r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact low r (List.mem_append_left _ (List.mem_append_right _ h))

end

/-! ## With the library -/

section
open ProverAsm.Witness.ColdLib ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All ProverAsm.Witness.States

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The scratches of the two workers, on the host. -/
abbrev scT : Scratches := scW (startOf cellsAt)

/-- **All premises of a row of `table_sumcheck::prove` hold together**, with two threads and four rounds (`a.n = 4`): the placed code, the library's contracts, the stacks and the state at the entry. Besides, the library's states have no
data in the hole. -/
theorem table_two : ∃ (_ : End) (k : Nat) (σ : RtState) (d : DataMem), HoleOff holeLib ∧ BusCalls holeLib holeLib.budget workerStack tbP cellW scT.off ∧ Placed tableCode k ∧ busStack holeLib.budget ≤ 0x20000 ∧
    argsT.n = 4 ∧ TableCall holeLib 0x20000 σ 2 pE wE tbP cellW scT argsT (mTab d) := by
  obtain ⟨_⟩ := end_exists
  have hC := busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := placed2 (f := Place.Bus5.fTableSumcheckProve) (Place.Lists.in_Bus5 (by simp [Place.Bus5.fns]))
  obtain ⟨σ, d, H, hi, hd⟩ := grown (ns := sizesT) hostFacts2 (by decide) (by decide +kernel) ents_ok.1 ents_ok.2 (by rw [blocks_eq]; exact ents_place)
  rw [blocks_eq] at H
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq => Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq => H.none (hU q hq)⟩
  exact ⟨inferInstance, k, σ.addOwn InHole, d, holeOff_lib, hC, hk, by decide, tab_n,
    table_pre_two (H.addOwn hU) hd hinv hostFacts2 ColdFill.threads2 (by decide), tb_eq.symm, show 2 < 2 ^ 56 by decide, show 56 < 2 ^ 32 by decide, by decide +kernel, by decide +kernel, fun q hq => by rw [show (mTab d).dmem.get? q = none from H.none (hU q hq)]; rfl⟩

/-- **So each row of `table_sumcheck::prove` says something there**: from this state the run comes to the row's cut, or an allocation was refused. With `need a` as `r < a.n` it is each of the four rounds. -/
theorem table_two_runs : ∃ (_ : End) (k : Nat) (σ : RtState) (d : DataMem), ∀ need Cut, FromTable holeLib holeLib.budget workerStack tbP cellW scT.off need Cut → need argsT →
    Eventually (step1 Host.exe) (fun st ↦ Cut k 0x20000 σ 2 pE wE scT argsT (mTab d) st ∨
      ∃ calls, tableJobAllocs calls ∧ StageStop { stageOf tableCode k 0 tableCode.length with disps := [⟨Kraken.label! tableProveLabel, calls⟩] }
        ⟨mTab d, Kraken.label! tableProveLabel⟩ st) ⟨mTab d, Kraken.label! tableProveLabel⟩ := by
  obtain ⟨_, k, σ, d, -, hC, hk, hS, -, hP⟩ := table_two
  exact ⟨inferInstance, k, σ, d, fun _ _ h hn => h hC k hk _ _ _ _ _ _ _ _ hS rfl rfl hn hP⟩

end

#guard_axioms table_pre_two
#guard_axioms table_two
#guard_axioms table_two_runs

end ProverAsm.Witness.TableTwo

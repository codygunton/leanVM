import ProverX64V3Clmul.Runtime.Witness.Joint.States.Kit
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusLibrary
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Commit.X64.Rows.SelectedBody
import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Witness.BusEntry
import ProverAsm.Heavy

/-!
# `table_sumcheck::prove` with two threads

**`table_two`**: on one host, with the model library of `bus_library`, all premises of a row of `table_sumcheck::prove` (`FromTable`) hold together. So they hold for the rounds (`TableRoundLoop`) and for the
return (`TableReturn`), which have the same entry. `table_two_runs` applies any such row there.

The pool has two threads, and the second one has not started (`PoolReady`, `sT`). The six tables have the heights `4, 3, 2, 1, 0, 0`, two columns each, and the summand `1 + col₀ + col₁ + col₀·col₁`; each scalar and
each word is `1`. So there are four rounds, and a table starts at each of them. The `ProverState` has a live block of 64 bytes for its proof, which is empty.

The host is the model host of two threads: the library is code on it (`LibcWitness`), and the runtime's state has the second thread and the ready pool. The thread model's own library, which runs the second thread, is
not on this host. No proof here uses the place of the library's code. It is no state that a run is shown to reach.
-/

namespace ProverAsm.Witness.TableTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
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

/-! ## The call's data -/

/-- The height of table `i`. -/
def tauT (i : Nat) : Nat := 4 - i

/-- A column of table `i`. -/
def colT (i : Nat) : List K := List.replicate (2 ^ tauT i) 1

/-- Table `i`. -/
def tabT (i : Nat) : TableInputData := ⟨tauT i, [colT i, colT i], [1, 1], [(0, 1, 1)], 1⟩

/-- Where table `i`'s data is. -/
def atT (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x20010000 + 0x1000 * i)

def bufsT (i : Nat) : TableInputBufs := ⟨atT i, off (atT i) 0x100, off (atT i) 0x200, [off (atT i) 0x300, off (atT i) 0x400]⟩

/-- The bytes of table `i`: its input, its coefficients, its product, its slice, its columns. -/
def tabEnts (i : Nat) : List Ent := [
  (off 0x20002000#64 (tableInputBytes * i), 96, inBytes (bufsT i) (tabT i)), (atT i, 48, es (tabT i).coeffs),
  (off (atT i) 0x100, 40, Commit.w 0 ++ Commit.w 1 ++ (1 : E).toBytes),
  (off (atT i) 0x200, 32, Commit.w (off (atT i) 0x300).toNat ++ Commit.w (2 ^ tauT i) ++ Commit.w (off (atT i) 0x400).toNat ++ Commit.w (2 ^ tauT i)),
  (off (atT i) 0x300, 8 * 2 ^ tauT i, (colT i).flatMap K.toBytes), (off (atT i) 0x400, 8 * 2 ^ tauT i, (colT i).flatMap K.toBytes)]

/-- The point, the `ProverState`, and the tables. -/
def esT : List Ent := [
  (0x20003000#64, 96, es (List.replicate 4 1)), (0x20004000#64, 240, List.replicate 240 0), (0x200040F0#64, 8, Commit.w 64),
  (0x200040F8#64, 8, Commit.w 0x100004D0), (0x20004100#64, 8, Commit.w 0), (0x20004108#64, 8, Commit.w 0), (0x20004110#64, 8, Commit.w 8),
  (0x20004118#64, 8, Commit.w 0)] ++ (List.range 6).flatMap tabEnts

/-- The arguments' regions: the result, the `ProverState`, the proof's block, the inputs, the point, the tables' data. -/
def rsT : List (BitVec 64 × Nat) := [(0x20001000#64, 24), (0x20004000#64, 288), (qT, 64), (0x20002000#64, 576), (0x20003000#64, 96)] ++
  (List.range 6).flatMap fun i ↦ [(atT i, 48), (off (atT i) 0x100, 40), (off (atT i) 0x200, 32), (off (atT i) 0x300, 8 * 2 ^ tauT i), (off (atT i) 0x400, 8 * 2 ^ tauT i)]

/-- The transcript: a proof with no bytes yet, in a block of 64. -/
def psT : PsArgs := ⟨spongeZ, [], [], ⟨⟨64, qT⟩, ⟨0, 8⟩, []⟩⟩

/-- **The arguments.** -/
def argsT : TableArgs := ⟨(List.range 6).map tabT, (List.range 6).map bufsT, List.replicate 4 1, psT⟩

/-- **The entry.** -/
def mTab [Kraken.Labels] [End] (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20200008, rdi := 0x20001000, rsi := 0x20002000, rdx := 0x20003000, rcx := 4, r8 := 0x20004000 }
  dmem := dT G C esT

/-- What no code writes, as `TablePre` lists it. -/
abbrev roT [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions tableRodata ++ vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

theorem data_tab : Data esT where
  len := by decide +kernel
  lay := by decide +kernel
  area := by decide +kernel

theorem tab_place : ∀ r ∈ rsT, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧ (r.1.toNat + r.2 ≤ 0x20100000 ∨ 0x20200008 + 8 ≤ r.1.toNat) := by
  decide +kernel

theorem tab_apart : rsT.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide +kernel

/-- The buffers' addresses are aligned, and no region wraps around. -/
theorem tab_addr : ∀ i < 6, (HdrOk 2 (atT i) 2 ∧ HdrOk 1 (off (atT i) 0x100) 1) ∧ (off (atT i) 0x200 ≠ 0 ∧ (off (atT i) 0x200).toNat % 8 = 0) ∧
    (off (atT i) 0x300 ≠ 0 ∧ (off (atT i) 0x300).toNat % 8 = 0) ∧ (off (atT i) 0x400 ≠ 0 ∧ (off (atT i) 0x400).toNat % 8 = 0) ∧ (off (atT i) 0x400).toNat + 128 ≤ 2 ^ 64 ∧
    (atT i).toNat + 0x400 ≤ (off (atT i) 0x400).toNat ∧ (off (atT i) 0x300).toNat + 128 ≤ 2 ^ 64 ∧ (off (atT i) 0x200).toNat + 32 ≤ 2 ^ 64 ∧ (off (atT i) 0x100).toNat + 40 ≤ 2 ^ 64 := by
  decide +kernel

theorem tableTables_mem : ∀ t ∈ tableRodata, t ∈ proveImageAll.tables := fun t ht => by
  refine List.mem_append_right _ ?_
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

theorem tableSlots : ∀ v ∈ tableVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel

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
variable [Kraken.Labels] {G C : Label → Nat} {S B : Nat}

theorem tab_args (hF : HostFacts G C) : ArgRegs rsT 0x20100000 0x20200008 := arg_regs hF tab_place tab_apart

theorem tab_still (hF : HostFacts G C) : ∀ r ∈ roT, Still r := fun r h => by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · refine still_index hF (ls := [inTaskTlsIndexLabel, workerIdTlsIndexLabel]) (fun l hl => ?_) r h
        rcases List.mem_cons.mp hl with rfl | hl
        · exact oodIndex_mem.1
        · obtain rfl := List.mem_singleton.mp hl
          exact oodIndex_mem.2
      · exact still_tables hF tableTables_mem r h
    · exact still_vtables hF tableSlots r h
  · obtain rfl := List.mem_singleton.mp h
    exact still_rc hF

variable [End]

theorem word_tab {a : BitVec 64} {v : Nat} (h : (a, 8, Commit.w v) ∈ esT) (hv : v < 2 ^ 64) : ProverAsm.Runtime.WordAt (dT G C esT) a 8 v := by
  have := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat v) (dT_holds (G := G) (C := C) data_tab _ h)
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at this

/-- Table `i`'s input, with its data. -/
theorem input_tab {i : Nat} (hi : i < 6) : TableInputAt (dT G C esT) (off 0x20002000#64 (tableInputBytes * i)) (bufsT i) (tabT i) := by
  obtain ⟨⟨h1, h2⟩, ⟨s0, s8⟩, ⟨c0, c8⟩, ⟨d0, d8⟩, n4, n0, n3, n2, n1⟩ := tab_addr i hi
  have hold : ∀ {e : Ent}, e ∈ tabEnts i → HoldsAt (dT G C esT) e.1 e.2.2 := fun h =>
    dT_holds data_tab _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩))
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
  have zero : ∀ {a : BitVec 64} {bs : List UInt8}, HoldsAt (dT G C esT) a bs → HoldsAt (dT G C esT) (a + 0#64) bs := fun h => by
    rw [BitVec.add_zero]
    exact h
  refine tableInputAt_of g0 h1 h2 ⟨by unfold NoWrap; show (atT i).toNat + 24 * 2 ≤ _; omega, g1⟩
    ⟨n1, fun j hj => ?_⟩ ⟨s0, s8⟩ (show 2 < 2 ^ 64 by decide) (show 4 - i < 2 ^ 64 by omega) ⟨n2, rfl, fun j hj => ?_⟩
  · have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    exact ⟨⟨show 0 < 2 ^ 64 by decide, zero p1⟩, ⟨show 1 < 2 ^ 64 by decide, p2⟩, p3⟩
  · have hj : j < 2 := hj
    have col : ∀ {a : BitVec 64}, a.toNat + 128 ≤ 2 ^ 64 → HoldsAt (dT G C esT) a ((colT i).flatMap K.toBytes) → KsAt (dT G C esT) a (colT i) :=
      fun h h' => ⟨by unfold NoWrap; rw [hl]; omega, h'⟩
    have len : ∀ {a : BitVec 64}, HoldsAt (dT G C esT) a (Commit.w (2 ^ tauT i)) → UsizeAt (dT G C esT) a (colT i).length := fun h => by
      rw [hl]
      exact ⟨by omega, h⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨⟨(off (atT i) 0x300).isLt, zero q1⟩, len q2, c0, c8, col n3 g4⟩
    · exact ⟨⟨(off (atT i) 0x400).isLt, q3⟩, len q4, d0, d8, col n4 g5⟩

/-- The `ProverState`. -/
theorem ps_tab (hF : HostFacts G C) : PsPre sT 0x20004000#64 psT (dT G C esT) := by
  refine ⟨⟨⟨_, state_zero, dT_holds data_tab (0x20004000#64, 240, List.replicate 240 0) (List.mem_of_getElem? (i := 1) rfl)⟩,
    ⟨⟨word_tab (a := 0x200040F0#64) (v := 64) (List.mem_of_getElem? (i := 2) rfl) (by decide),
      word_tab (a := 0x200040F8#64) (v := 0x100004D0) (List.mem_of_getElem? (i := 3) rfl) (by decide),
      word_tab (a := 0x20004100#64) (v := 0) (List.mem_of_getElem? (i := 4) rfl) (by decide), Nat.zero_le _⟩, fun b hb => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    ⟨word_tab (a := 0x20004108#64) (v := 0) (List.mem_of_getElem? (i := 5) rfl) (by decide), word_tab (a := 0x20004110#64) (v := 8) (List.mem_of_getElem? (i := 6) rfl) (by decide),
      word_tab (a := 0x20004118#64) (v := 0) (List.mem_of_getElem? (i := 7) rfl) (by decide), Nat.zero_le _⟩,
    fun b hb => absurd hb List.not_mem_nil, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩, rfl, rc_at hF data_tab⟩
  · have hb : b ∈ [(qT, 64)] := hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨block_live, dT_mapped (A := 0x100004D0) (n := 64) data_tab (by decide), by unfold NoWrap; decide⟩
  · show ProverAsm.Statement.TranscriptTier.Disjoint [(0x20004000#64, 288), (qT, 64)]
    refine ⟨?_, ?_⟩
    · unfold NoWrap
      decide
    · unfold Apart
      decide

theorem stack_tab (hS : S ≤ 0x100008) : StackAt (mTab G C) S 0x20100000 0x20200008 := ⟨rfl, by omega, by decide, by decide⟩

/-- **`table_sumcheck::prove`'s precondition holds at `mTab`**, with two threads and `S` bytes of stack. -/
theorem table_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100008) : TablePre (wrt B) S sT 2 pE wE cellW (scW C) argsT (mTab G C) := by
  have hD := data_tab
  have hs : StackAt (mTab G C) S 0x20100000 0x20200008 := stack_tab hS
  have hx := index_args (G := G) hF hT hD
  have hst := tab_still (G := G) hF
  have hm : (mTab G C).dmem = dT G C esT := rfl
  have htab : TablesAt (mTab G C) S tableRodata := hs.tables hF hD hm tableTables_mem
  have hreg : argsT.regions (mTab G C) = rsT := rfl
  have rIdx : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel], r ∈ roT := fun r h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have rTab : ∀ r ∈ tableRegions tableRodata, r ∈ roT := fun r h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have rVt : ∀ r ∈ vtableRegions (dispatchVtables (tableVtables ++ fillEqVtables)), r ∈ roT := fun r h => List.mem_append_left _ (List.mem_append_right _ h)
  have rRc : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ roT := List.mem_append_right _ List.mem_cons_self
  have kinds : ∀ r ∈ rsT ++ [(itT, 1)] ++ roT, (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ roT := fun r h => by
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).imp ((tab_args hF).calm r) fun h => .inl (List.mem_singleton.mp h)
    · exact .inr (.inr h)
  unfold TablePre
  dsimp only
  rw [hreg]
  refine ⟨rfl, show (0x20200008#64).toNat % 16 = 8 by decide, hs.rtPre hF hD hm, pool_readyT hF hT hD, dT_mapped (A := 0x20001000) hD (by decide), rfl, rfl, fun i hi => ?_,
    tab_shape, tab_cols, rfl, ⟨show (0x20003000#64).toNat + 24 * 4 ≤ 2 ^ 64 by decide, dT_holds hD (0x20003000#64, 96, es (List.replicate 4 1)) (List.mem_of_getElem? (i := 0) rfl)⟩, Nat.le_of_eq tab_n, ps_tab hF,
    ⟨htab, fun q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩ => ?_⟩, fun v hv => vtables_at hF hD tableSlots hv,
    args_panic hF hT hD hm (ts := []) (fun r h => .inl ((tab_args hF).calm r h)) (fun _ h => absurd h List.not_mem_nil) hs,
    args_rodata hF hD hm hst fun r h => ?_, (tab_args hF).regions hF hT hst hs, args_scratch hT hst kinds, hs.scratch_off hT, args_shared hF hT hD hm kinds hst hs,
    index_at hF hD oodIndex_mem.1, index_at hF hD oodIndex_mem.2, hx.2⟩
  · have e1 : argsT.bufs.getD i default = bufsT i := by simp [argsT, hi]
    have e2 : argsT.ts.getD i default = tabT i := by simp [argsT, hi]
    rw [e1, e2]
    exact input_tab hi
  · have h1 := ((hst r (rTab r hr)).2.2 q hq).1
    have h2 := ((tab_args hF).calm r' hr' q hq').2.2.1
    omega
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl (rTab r h)
        · exact (List.mem_cons.mp h).elim .inr fun h => .inl (by rw [List.mem_singleton.mp h]; exact rRc)
      · exact .inl (rIdx r h)
    · exact .inl (rVt r h)

end

/-! ## With the library -/

section
open ProverAsm.Witness.ColdLib ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of a row of `table_sumcheck::prove` hold together**, with two threads and four rounds (`a.n = 4`): the placed code, the library's contracts, the stacks and the state at the entry. -/
theorem table_two : ∃ (_ : End) (k Sw : Nat), BusCalls (wrt 1312) 1312 Sw tbP cellW (scW (startOf cellsAt)).off ∧ Placed tableCode k ∧ busStack 1312 ≤ 0x20000 ∧ (wrt 1312).budget = 1312 ∧ argsT.n = 4 ∧
    TableCall (wrt 1312) 0x20000 sT 2 pE wE tbP cellW (scW (startOf cellsAt)) argsT (mTab slotOf (startOf cellsAt)) := by
  obtain ⟨_⟩ := end_exists
  have hC := bus_library (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := Deployment.C4.Target.placed_at hC.list 0 (b := 86) (F := tableCode) rfl rfl
  exact ⟨inferInstance, k, _, hC, hk, by decide, rfl, tab_n, table_pre_two hostFacts2 ColdFill.threads2 (by decide), tb_eq.symm, show 2 < 2 ^ 56 by decide, show 0 < 2 ^ 32 by decide⟩

/-- **So each row of `table_sumcheck::prove` says something there**: from this state the run comes to the row's cut, or an allocation was refused. With `need a` as `r < a.n` it is each of the four rounds. -/
theorem table_two_runs : ∃ (_ : End) (k Sw : Nat), ∀ need Cut, FromTable (wrt 1312) 1312 Sw tbP cellW (scW (startOf cellsAt)).off need Cut → need argsT →
    Eventually (step1 Host.exe) (fun st ↦ Cut k 0x20000 sT 2 pE wE (scW (startOf cellsAt)) argsT (mTab slotOf (startOf cellsAt)) st ∨
      ∃ calls, tableJobAllocs calls ∧ StageStop { stageOf tableCode k 0 tableCode.length with disps := [⟨Kraken.label! tableProveLabel, calls⟩] }
        ⟨mTab slotOf (startOf cellsAt), Kraken.label! tableProveLabel⟩ st) ⟨mTab slotOf (startOf cellsAt), Kraken.label! tableProveLabel⟩ := by
  obtain ⟨_, k, Sw, hC, hk, hS, hB, -, hP⟩ := table_two
  exact ⟨inferInstance, k, Sw, fun _ _ h hn => h hC k hk _ _ _ _ _ _ _ _ hS hB rfl hn hP⟩

end

#guard_axioms table_pre_two
#guard_axioms table_two
#guard_axioms table_two_runs

end ProverAsm.Witness.TableTwo

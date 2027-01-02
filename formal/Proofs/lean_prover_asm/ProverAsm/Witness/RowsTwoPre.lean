module

public import ProverAsm.Witness.RowsTwo
import ProverAsm.Witness.TransformTwoOnce
import ProverAsm.Heavy

/-!
# All premises of the dispatches of `rows` hold together

`br1_premises_two`, `br2_premises_two` and `run_premises_two` are the premises of `br1_dispatch`, `br2_dispatch` and
`run_dispatch` on the call, the job and the state, in the state of `RowsTwo.lean`: two threads, two tasks, and `IN_TASK`
is `0`. So each dispatch goes to the pool.

The host stays a variable. `HostFacts` and `ThreadFacts` speak of its layout. The places of the code, the entry of the
job's vtable and the contracts of the runtime, of the pool and of `run_layers` are premises on the host, not on the
state. This file says nothing of them.

`br_at_two` and `rb_at_two` are the preconditions `BrAt` and `RbAt` of the two jobs' claims, at the closure's entry in
this thread (a dispatch of one worker), from the same premises on the host.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Statement (tableRegions tableAlign)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLive)
open ProverX64V3Clmul.Ntt.BuiltRows (Arm BrArgs BrAt)
open ProverX64V3Clmul.Ntt.Rebuild (RbArgs RbAt)
open ProverX64V3Clmul.Ntt.RowsDisp

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

@[expose] public section

/-- The regions of `brT` in the call's data: its words, the parts, the parts' own words and sources. -/
def brA : List (BitVec 64 × Nat) := [
  (0x20001000#64, 16), (0x20001100#64, 24), (0x20001200#64, 8), (0x20001300#64, 24), (0x20001400#64, 1),
  (0x20001500#64, 8), (0x20001600#64, 40), (0x20001700#64, 16), (0x20001800#64, 24), (0x20001900#64, 8),
  (0x20001A00#64, 8), (0x20001B00#64, 8), (0x20001C00#64, 8)]
def brP : List (BitVec 64 × Nat) := [(0x20001D00#64, 48), (0x20001D30#64, 48)]
def brQ : List (BitVec 64 × Nat) := [
  (0x20001E00#64, 8), (0x20001E10#64, 16), (0x20001F00#64, 16), (0x20001E08#64, 8), (0x20001E20#64, 8),
  (0x20001F10#64, 16)]

/-- The regions of `rbT` in the call's data: its words, the records, the live rows. -/
def rbA : List (BitVec 64 × Nat) := [
  (0x20003000#64, 8), (0x20003100#64, 8), (0x20003200#64, 72), (0x20003300#64, 8), (0x20003400#64, 8),
  (0x20003500#64, 8), (0x20003600#64, 8)]
def rbP : List (BitVec 64 × Nat) := [(0x20003700#64, 48), (0x20003730#64, 48)]
def rbQ : List (BitVec 64 × Nat) := [(0x20003800#64, 16), (0x20003810#64, 8)]

/-- **What a dispatch of `rows` asks of the call and of the state `d` at its first test**: the tasks and the threads are
two or more, and `O` is the output. -/
structure DispPremises [Host] (X : PubSite) (S : Nat) (c : Call) (O : BitVec 64 → Prop) (d : MachineData) : Prop where
  rt : c.rt = wrt 64
  stack : c.S = S
  threads : 2 ≤ c.T
  tasks : 2 ≤ c.n
  pre : Pre X c
  task : TaskOk c
  head : HeadOk c
  out : OutOk c O
  outRo : OutRo c X O
  arg : ArgOk c O
  mem : d.dmem = c.m0.dmem
  rsp : rspOf d = c.fbase + 8#64
  df : d.df = false

/-- **All premises of `br1_dispatch` or `br2_dispatch` on the state**, for the copy `v` of the closure at `kb`; `W` has
the frame's words. -/
def BrPremises [Host] (X : PubSite) (W : Call → MachineData → Prop) (v : Arm) (S kb ka kf kr N0 : Nat) : Prop :=
  ∃ (c : Call) (x : BrArgs) (d : MachineData), x.v = v ∧ DispPremises X S c x.Out d ∧
    BrJob X c x kb ka kf kr N0 ∧ (reg d .r12).toNat = c.n ∧ W c d

/-- **All premises of `run_dispatch` on the state.** -/
def RunPremises [Host] (S kb ka kf kr kl N0 : Nat) : Prop :=
  ∃ (c : Call) (x : RbArgs) (d : MachineData), DispPremises runSite S c x.Out d ∧
    RbJob runSite c x kb ka kf kr kl N0 ∧ RunPre c x d

/-- **The state at the entry of a job's closure** in this thread, as at the base. -/
def eR [Host] [End] (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x200FFDA8 }
  dmem := dR G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

public section

/-! ## The image -/

theorem two_le : 2 ≤ 2 ^ 62 := by decide

theorem rows_slot : ∀ v ∈ rowsVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel

theorem rows_quiet : ∀ v ∈ rowsVtables, ∀ s ∈ busyStatics, s.1 ≠ v.1 := by decide +kernel

theorem sites_mem : (br1Site.vtl, br1Site.tramp) ∈ rowsVtables ∧ (br2Site.vtl, br2Site.tramp) ∈ rowsVtables ∧
    (runSite.vtl, runSite.tramp) ∈ rowsVtables := by decide +kernel

section
variable [Host] {G C : Label → Nat}

/-- A label's window is low. -/
theorem label_at (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) :
    (addrOf l).toNat + 0x4000 ≤ 0x5000000 := by
  have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hl
  have hn := hF.few
  have e : (addrOf l).toNat = idxAddr proveLabels l := by
    rw [hF.data l hl, nat_ofNat (by unfold idxAddr; omega)]
  rw [e]
  unfold idxAddr
  omega

variable [End] {S : Nat} {O : BitVec 64 → Prop} {q : BitVec 64}

/-! ## The bytes -/

/-- The tables of `run_layers` are aligned. -/
theorem rows_aligned (hF : HostFacts G C) : ∀ t ∈ runLayersTables, (addrOf t.1).toNat % tableAlign t.1 = 0 :=
  fun t ht => ((file_at hF (data_rows itT)).table t (transform_mem (run_mem ht))).2

theorem stack_rows (hS : S ≤ 65536) : StackAt (cR G C S).m0 S 0x200F0008 0x20100008 where
  rsp := rfl
  room := by omega
  low := by decide
  top := by decide

theorem base_rows : (cR G C S).fbase = BitVec.ofNat 64 0x200FFDA8 := by
  show (0x20100008#64 - BitVec.ofNat 64 608 : BitVec 64) = _
  decide

theorem fr_rows (o : Nat) : (cR G C S).fr o = BitVec.ofNat 64 (0x200FFDA8 + o) := by
  unfold Call.fr
  rw [base_rows, ← BitVec.ofNat_add]

/-- **A byte of the call's data**, off the stack and the output, is off all that changes. -/
theorem far_area (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (hq : Area q)
    (hs : q.toNat < 0x200F0008 ∨ 0x20100010 ≤ q.toNat) (ho : ¬ O q) : Far (cR G C S) O q := by
  have hb : ¬ Busy q := fun h => busy_area (fun _ h => (win_low hF h).2) h hq
  refine ⟨free_own hF (.inl hq), fun h => ?_, ?_, fun h => hb (scratch_busy hT h),
    fun h => hb (busy_at hF hT (data_rows itT) h), fun h => ?_, ho, ?_⟩
  · have := (stack_rows hS).inside h
    omega
  · unfold Area at hq
    exact got_byte hF (by omega)
  · have hi := it_at hT
    unfold Area at hq
    rw [h] at hq
    have : (cR G C S).it.toNat = itT.toNat := rfl
    omega
  · unfold Area at hq
    exact dT_some (data_rows itT) (by omega)

/-- **A byte of the image** that is of no static of the pool. -/
theorem far_image (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {l : Label}
    (hl : ∀ s ∈ busyStatics, s.1 ≠ l) (h : Win l q) (ho : ¬ O q) : Far (cR G C S) O q := by
  have hq := win_low hF h
  have hb : ¬ Busy q := busy_win hl h hq.2
  refine ⟨fun ho => ?_, fun h => ?_, got_byte hF (by omega), fun h => hb (scratch_busy hT h),
    fun h => hb (busy_at hF hT (data_rows itT) h), fun h => ?_, ho, dT_some (data_rows itT) (by omega)⟩
  · have := own_at ho
    omega
  · have := (stack_rows hS).inside h
    omega
  · have hi := it_at hT
    rw [h] at hq
    have : (cR G C S).it.toNat = itT.toNat := rfl
    omega

/-- The tables of `run_layers` and the `tls_index` of `SCRATCH`. -/
theorem far_ro (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {r : BitVec 64 × Nat}
    (hr : r = (addrOf scratchTlsIndexLabel, 16) ∨ r ∈ tableRegions runLayersTables) :
    NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → q.toNat < 0x5000000 ∧ ∀ O : BitVec 64 → Prop, ¬ O q →
      Far (cR G C S) O q := by
  have go : ∀ {l : Label} {n : Nat}, l ∈ proveLabels → n ≤ 0x4000 → (∀ s ∈ busyStatics, s.1 ≠ l) →
      NoWrap (addrOf l) n ∧ ∀ q, InRange (addrOf l) n q → q.toNat < 0x5000000 ∧ ∀ O : BitVec 64 → Prop, ¬ O q →
        Far (cR G C S) O q := fun hl hn hb => by
    have h1 := label_at hF hl
    exact ⟨by unfold NoWrap; omega, fun q hq => ⟨(win_low hF (win_of0 hF hl hn hq)).2,
      fun O ho => far_image hF hT hS hb (win_of0 hF hl hn hq) ho⟩⟩
  rcases hr with rfl | hr
  · exact go (n := 16) (tls_label ProverAsm.Contract.Prove.EntryImage.scratch_mem) (by decide)
      (index_quiet _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have hm := transform_mem (run_mem ht)
    exact go (table_label hm) (prove_fits.tables t hm) (tables_quiet.1 t.1 (List.mem_map.mpr ⟨t, run_mem ht, rfl⟩)).1

/-- **A word of the frame that neither the site nor the head writes.** -/
theorem frame_rows {X : PubSite} {o n : Nat} (ho : 16 ≤ o ∧ o + n ≤ 616)
    (hw : ∀ w ∈ X.wr ++ X.pre, w.1 + w.2 ≤ 616 ∧ (w.1 + w.2 ≤ o ∨ o + n ≤ w.1))
    (hq : InRange (BitVec.ofNat 64 (0x200FFDA8 + o)) n q) : (cR G C S).InFrame X q := by
  have h1 := rgN hq (by omega)
  have off : ∀ w ∈ X.wr ++ X.pre, ¬ InRange ((cR G C S).fbase + BitVec.ofNat 64 w.1) w.2 q := fun w hm h => by
    obtain ⟨h2, h3⟩ := hw w hm
    rw [base_rows, ← BitVec.ofNat_add] at h
    have := rgN h (by omega)
    omega
  refine ⟨?_, ?_, fun ⟨w, hm, h⟩ => off w (List.mem_append_left _ hm) h,
    fun ⟨w, hm, h⟩ => off w (List.mem_append_right _ hm) h⟩
  · rw [base_rows, NativeRustcX64.Sym.inRange_iff (by decide), nat_ofNat (by decide)]
    omega
  · rw [base_rows, nat_ofNat (by decide)]
    omega

/-! ## The call -/

omit [End] in
/-- The `call` slot of a job's vtable is in the vtable's window. -/
theorem slot_rows (hF : HostFacts G C) {X : PubSite} (hX : (X.vtl, X.tramp) ∈ rowsVtables)
    (h : InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q) : Win X.vtl q :=
  win_of hF (slot_label (rows_slot _ hX)) (prove_fits.slots _ (rows_slot _ hX)) h

/-- **What a function that dispatches knows of the pool's bytes.** -/
theorem entry_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {X : PubSite}
    (hX : (X.vtl, X.tramp) ∈ rowsVtables) :
    EntryOk (wrt 64) S sT 2 pE wE cellW (scW C) [] (addrOf X.vtl) (cR G C S).m0 := by
  have hD : Data (esR (itT : BitVec 64)) := data_rows itT
  have hs := stack_rows (G := G) (C := C) hS
  exact {
    rt := hs.rtPre hF hD rfl
    ready := pool_readyT hF hT hD
    shared := FreeRegs.shared hF hT hD rfl (fun _ h => absurd h List.not_mem_nil) hs
    scr := fun q h => hs.scratch hF hT h
    given := fun _ ⟨_, h, _⟩ => absurd h List.not_mem_nil
    ro := fun _ _ _ ⟨_, h, _⟩ => absurd h List.not_mem_nil
    vt := fun q h => by
      have F : Far (cR G C S) (fun _ => False) q := far_image hF hT hS (rows_quiet _ hX) (slot_rows hF hX h) id
      exact ⟨F.some, F.own, F.stack, by
        rw [List.append_nil]
        exact F.scr⟩ }

theorem rsp_rows : rspOf (cR G C S).m0 = 0x20100008#64 := rfl

theorem it_rows : (cR G C S).it = itT := rfl

/-- The `call` slot is off what the pool's threads write, and is not `IN_TASK`. -/
theorem vt_off_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {X : PubSite}
    (hX : (X.vtl, X.tramp) ∈ rowsVtables) (h : InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q) :
    ¬ PoolMem pE wE 2 (dR G C) q ∧ ¬ LateMem sT 2 tbE q ∧ q ≠ (cR G C S).it := by
  have hw := slot_rows hF hX h
  have F : Far (cR G C S) (fun _ => False) q := far_image hF hT hS (rows_quiet _ hX) hw id
  have hb : ¬ Busy q := busy_win (rows_quiet _ hX) hw (win_low hF hw).2
  exact ⟨fun h' => hb (busy_at hF hT (data_rows itT) (.inl (.inl h'))), fun h' => hb (late_busy hF hT h'), F.task⟩

omit [End] in
/-- `IN_TASK` is none of the words that a worker's start only reads. -/
theorem it_ro_rows (hF : HostFacts G C) (hT : ThreadFacts C) : ¬ ThreadRo itT := fun h => by
  have h1 := ro_low hF (.inl ⟨Nat.le_refl 2, h⟩)
  have h2 := it_at hT
  omega

/-- The `call` slots of `rows`' vtables. -/
theorem vtable_rows (hF : HostFacts G C) {v : Label × Label} (hv : v ∈ rowsVtables) :
    VtableSlotAt (dR G C) (addrOf v.1) vtableCall (Kraken.label! v.2) := by
  have hD : Data (esR (itT : BitVec 64)) := data_rows itT
  exact vtables_at (vs := rowsVtables) (o := vtableCall) hF hD rows_slot hv

/-- **`Pre`**, at a site whose job's vtable is one of `rows`'. -/
theorem pre_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (h608 : 608 ≤ S) {X : PubSite}
    (hX : (X.vtl, X.tramp) ∈ rowsVtables) : Pre X (cR G C S) := by
  have ha : (rspOf (cR G C S).m0).toNat % 16 = 8 := by
    rw [rsp_rows]
    decide
  have hn : NoWrap (addrOf globalPanicCountLabel) 8 := by
    have := (panic_low hF).1
    unfold NoWrap
    omega
  have hi : ¬ ThreadRo (cR G C S).it := by
    rw [it_rows]
    exact it_ro_rows hF hT
  exact ⟨entry_rows hF hT hS hX, ha, h608, two_le, vtable_rows (v := (X.vtl, X.tramp)) hF hX,
    fun _ q h => vt_off_rows hF hT hS hX h, fun _ => hi, hn⟩

/-- **`TaskOk`.** -/
theorem task_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) : TaskOk (cR G C S) := by
  have hi := it_at hT
  have o : ¬ sT.own itT := fun h => by
    have := own_at h
    omega
  have k : ¬ scratchRet (cR G C S).m0 S itT := fun h => by
    have := (stack_rows hS).inside h
    omega
  have g : GotApart itT 1 := got_byte hF (by omega)
  exact ⟨o, k, it_scratch hT, g, it_used hF hT (data_rows itT), dT_some (data_rows itT) (q := itT) (by omega)⟩

/-- **`HeadOk`.** -/
theorem head_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) : HeadOk (cR G C S) := by
  obtain ⟨h1, h2, h3⟩ := index_at hF (data_rows itT) inTask_index
  refine ⟨it_clear hF hT (data_rows itT), h1, h2, h3, fun q h h' => ?_⟩
  have h4 := (win_low hF (win_of0 hF (tls_label inTask_index) (n := 16) (by decide) h)).2
  have h5 := (stack_rows hS).inside h'
  omega

/-- **`OutOk`** for an output in the call's data. -/
theorem out_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536)
    (hO : ∀ q, O q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000) : OutOk (cR G C S) O := by
  have far : ∀ q, O q → Far (cR G C S) (fun _ => False) q := fun q h => by
    have := hO q h
    exact far_area hF hT hS (by unfold Area; omega) (.inl (by omega)) id
  exact ⟨fun q h => (far q h).own, fun q h => (far q h).stack, fun q h => (far q h).scr, fun q h => (far q h).pool,
    fun q h => (far q h).task, fun q h => (far q h).some⟩

/-- **`OutRo`** for such an output. -/
theorem out_ro_rows (hF : HostFacts G C) {X : PubSite} (hX : (X.vtl, X.tramp) ∈ rowsVtables)
    (hO : ∀ q, O q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000) : OutRo (cR G C S) X O where
  got q h := got_byte hF (by
    have := hO q h
    omega)
  ro _ q h h' := by
    have h1 := ro_low hF (.inl ⟨Nat.le_refl 2, h'⟩)
    have h2 := hO q h
    omega
  vt q h h' := by
    have h1 := (win_low hF (slot_rows hF hX h')).2
    have h2 := hO q h
    omega

/-- **`ArgOk`** for such an output. -/
theorem arg_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536)
    (hO : ∀ q, O q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000) : ArgOk (cR G C S) O := by
  have at_ : ∀ q, InRange ((cR G C S).fr 616) 8 q → 0x20100010 ≤ q.toNat ∧ q.toNat < 0x20100018 := fun q h => by
    rw [fr_rows] at h
    exact rgN h (by decide)
  have far : ∀ q, InRange ((cR G C S).fr 616) 8 q → Far (cR G C S) O q := fun q h => by
    have h1 := at_ q h
    refine far_area hF hT hS (by unfold Area; omega) (.inr (by omega)) fun ho => ?_
    have := hO q ho
    omega
  refine ⟨?_, fun q h => (far q h).own, fun q h => (far q h).stack, fun q h => (far q h).scr,
    fun q h => (far q h).pool, fun q h => (far q h).out, fun q h => (far q h).task, ?_⟩
  · rw [fr_rows]
    unfold NoWrap
    decide
  · rw [fr_rows]
    exact dT_mapped (data_rows itT) (by decide)

/-- **The call's clauses**, at a site whose job's vtable is one of `rows`', for an output in the call's data. -/
theorem disp_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (h608 : 608 ≤ S) {X : PubSite}
    (hX : (X.vtl, X.tramp) ∈ rowsVtables) (hO : ∀ q, O q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000) :
    DispPremises X S (cR G C S) O (mR G C) where
  rt := rfl
  stack := rfl
  threads := Nat.le_refl 2
  tasks := Nat.le_refl 2
  pre := pre_rows hF hT hS h608 hX
  task := task_rows hF hT hS
  head := head_rows hF hT hS
  out := out_rows hF hT hS hO
  outRo := out_ro_rows hF hX hO
  arg := arg_rows hF hT hS hO
  mem := rfl
  rsp := by
    rw [base_rows]
    show (0x200FFDB0#64 : BitVec 64) = _
    decide
  df := rfl

/-- **The regions of a job**: in the call's data off the output, read-only bytes of the image, or in the frame. -/
theorem reads_rows (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {r : BitVec 64 × Nat}
    (hO : ∀ q, O q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000)
    (h : (0x20001000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2002C000 ∧ ∀ q, O q → ¬ InRange r.1 r.2 q) ∨
      r = (addrOf scratchTlsIndexLabel, 16) ∨ r ∈ tableRegions runLayersTables) :
    NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → Far (cR G C S) O q := by
  rcases h with ⟨h1, h2, h3⟩ | h
  · refine ⟨by unfold NoWrap; omega, fun q hq => ?_⟩
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    exact far_area hF hT hS (by unfold Area; omega) (.inl (by omega)) fun ho => h3 q ho hq
  · obtain ⟨h1, h2⟩ := far_ro (S := S) hF hT hS h
    exact ⟨h1, fun q hq => (h2 q hq).2 O fun ho => by
      have := (h2 q hq).1
      have := hO q ho
      omega⟩

/-! ## `built_rows`' job -/

omit [Host] [End] in
/-- The table's regions. -/
theorem ntt_regs : nttRegions 0x20010000#64 0x20011000#64 0x20020000#64 8 =
    [(0x20010000#64, 48), (0x20011000#64, 288), (0x20020000#64, 49152)] := by
  unfold nttRegions
  rw [length_evals]
  rfl

omit [End] in
/-- The regions of `brT`. -/
theorem br_regs (v : Arm) (e : BitVec 64) : ∀ r ∈ (brT v e).rs, r = (e, 8) ∨
    (0x20001000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2002C000 ∧
      (r.1.toNat + r.2 ≤ 0x20002000 ∨ 0x20003000 ≤ r.1.toNat)) ∨
    r = (addrOf scratchTlsIndexLabel, 16) ∨ r ∈ tableRegions runLayersTables := by
  have hrs : (brT v e).rs = ((e, 8) :: brA ++ [(addrOf scratchTlsIndexLabel, 16)]) ++
      (nttRegions 0x20010000#64 0x20011000#64 0x20020000#64 8 ++ tableRegions runLayersTables ++ brP ++ brQ) := by
    cases v <;> rfl
  have hA : ∀ r ∈ brA ++ [(0x20010000#64, 48), (0x20011000#64, 288), (0x20020000#64, 49152)] ++ brP ++ brQ,
      0x20001000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2002C000 ∧
        (r.1.toNat + r.2 ≤ 0x20002000 ∨ 0x20003000 ≤ r.1.toNat) := by decide +kernel
  intro r hr
  rw [hrs, ntt_regs] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hr with ((rfl | hr) | hr) | (((hr | hr) | hr) | hr)
  · exact .inl rfl
  · exact .inr (.inl (hA r (.inl (.inl (.inl hr)))))
  · exact .inr (.inr (.inl hr))
  · exact .inr (.inl (hA r (.inl (.inl (.inr hr)))))
  · exact .inr (.inr (.inr hr))
  · exact .inr (.inl (hA r (.inl (.inr hr))))
  · exact .inr (.inl (hA r (.inr hr)))

omit [Host] [End] in
/-- The output of `brT`, by part. -/
theorem br_part {v : Arm} {e : BitVec 64} {i : Nat} (hi : i < 2)
    (h : InRange ((brT v e).part i).dst ((brT v e).outLen i) q) :
    0x20002000 + 16 * i ≤ q.toNat ∧ q.toNat < 0x20002010 + 8 * i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact rgN (A := 0x20002000) (n := 16) h (by decide)
  · exact rgN (A := 0x20002010) (n := 8) h (by decide)

omit [Host] [End] in
theorem br_out {v : Arm} {e : BitVec 64} (h : (brT v e).Out q) : 0x20002000 ≤ q.toNat ∧ q.toNat < 0x20003000 := by
  obtain ⟨i, hi, h⟩ := h
  have hi : i < 2 := hi
  have := br_part hi h
  omega

variable {kb ka kf kr kl N0 : Nat}

/-- **`BrJob`** for the state, at a site whose environment is the frame's word at `o`. -/
theorem br_job (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {X : PubSite} {v : Arm}
    (hb : NativeRustcX64.Placed v.code kb) (ha : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (hL : RunLayersLive N0)
    (hent : Kraken.label! X.tramp = Host.addrOf (kb + 0)) (ho : 16 ≤ X.env ∧ X.env + 8 ≤ 616)
    (hw : ∀ w ∈ X.wr ++ X.pre, w.1 + w.2 ≤ 616 ∧ (w.1 + w.2 ≤ X.env ∨ X.env + 8 ≤ w.1))
    (he : UsizeAt (dR G C) (BitVec.ofNat 64 (0x200FFDA8 + X.env)) 0x20001000) :
    BrJob X (cR G C S) (brT v (BitVec.ofNat 64 (0x200FFDA8 + X.env))) kb ka kf kr N0 where
  code := hb
  reserve := ha
  grow := hg
  register := hr
  layers := hL
  entry := hent
  data := (fr_rows _).symm
  cnt := rfl
  shape := br_shape v _
  nw r hr := by
    rcases br_regs v _ r hr with rfl | ⟨h1, h2, -⟩ | h
    · show (BitVec.ofNat 64 (0x200FFDA8 + X.env)).toNat + 8 ≤ 2 ^ 64
      rw [nat_ofNat (by omega)]
      omega
    · unfold NoWrap
      omega
    · exact (far_ro (S := S) hF hT hS h).1
  aligned := rows_aligned hF
  words := br_words hF v he
  reads q hq := by
    obtain ⟨r, hr, hq⟩ := hq
    have hO : ∀ q, (brT v (BitVec.ofNat 64 (0x200FFDA8 + X.env))).Out q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000 :=
      fun q h => by
        have := br_out h
        omega
    rcases br_regs v _ r hr with rfl | ⟨h1, h2, h3⟩ | h
    · exact .inl (frame_rows ho hw hq)
    · refine .inr ((reads_rows hF hT hS hO (.inl ⟨h1, h2, fun q ho hq => ?_⟩)).2 q hq)
      have h4 := br_out ho
      have h5 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
    · exact .inr ((reads_rows hF hT hS hO (.inr h)).2 q hq)
  outNw i hi := by
    have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (show 0x20002000 + 16 ≤ 2 ^ 64 by decide)
    · exact (show 0x20002010 + 8 ≤ 2 ^ 64 by decide)
  outApart i hi j hj hij q h h' := by
    have hi : i < 2 := hi
    have hj : j < 2 := hj
    have h1 := br_part hi h
    have h2 := br_part hj h'
    omega
  tls := index_at hF (data_rows itT) ProverAsm.Contract.Prove.EntryImage.scratch_mem
  dtp := (loader_at (m := mR G C) hF (data_rows itT) rfl).scratch
  cxa := (loader_at (m := mR G C) hF (data_rows itT) rfl).cxa
  small := by
    show (1 * 2 ^ (8 - 7) + 7) / 8 < 2 ^ 55
    decide

/-! ## `Rebuild::run`'s job -/

omit [End] in
/-- The regions of `rbT`. -/
theorem rb_regs : ∀ r ∈ rbT.rs, r = (0x200FFE40#64, 64) ∨
    (0x20001000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2002C000 ∧
      (r.1.toNat + r.2 ≤ 0x20004000 ∨ 0x20005000 ≤ r.1.toNat)) ∨
    r = (addrOf scratchTlsIndexLabel, 16) ∨ r ∈ tableRegions runLayersTables := by
  have hrs : rbT.rs = ((0x200FFE40#64, 64) :: rbA ++ [(addrOf scratchTlsIndexLabel, 16),
      (0x20003A00#64, 8 * rbT.msg.size)]) ++ (nttRegions 0x20010000#64 0x20011000#64 0x20020000#64 8 ++
        tableRegions runLayersTables ++ rbP ++ rbQ) := rfl
  have hA : ∀ r ∈ rbA ++ [(0x20003A00#64, 512)] ++ [(0x20010000#64, 48), (0x20011000#64, 288),
      (0x20020000#64, 49152)] ++ rbP ++ rbQ, 0x20001000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2002C000 ∧
        (r.1.toNat + r.2 ≤ 0x20004000 ∨ 0x20005000 ≤ r.1.toNat) := by decide +kernel
  intro r hr
  rw [hrs, ntt_regs, show rbT.msg.size = 64 from Array.size_replicate] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hr with ((rfl | hr) | (hr | hr)) | (((hr | hr) | hr) | hr)
  · exact .inl rfl
  · exact .inr (.inl (hA r (.inl (.inl (.inl (.inl hr))))))
  · exact .inr (.inr (.inl hr))
  · exact .inr (.inl (hA r (.inl (.inl (.inl (.inr hr))))))
  · exact .inr (.inl (hA r (.inl (.inl (.inr hr)))))
  · exact .inr (.inr (.inr hr))
  · exact .inr (.inl (hA r (.inl (.inr hr))))
  · exact .inr (.inl (hA r (.inr hr)))

omit [Host] [End] in
theorem rb_out (h : rbT.Out q) : 0x20004000 ≤ q.toNat ∧ q.toNat < 0x20005000 := by
  have := rgN (A := 0x20004000) (n := 3072) h (by decide)
  omega

/-- **`RbJob`** for the state. -/
theorem rb_job (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536)
    (hb : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb)
    (ha : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hl : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl) (hL : RunLayersLive N0)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0)) :
    RbJob runSite (cR G C S) rbT kb ka kf kr kl N0 where
  code := hb
  reserve := ha
  grow := hg
  register := hr
  fill := hl
  layers := hL
  entry := hent
  data := (fr_rows 152).symm
  cnt := show 2 ^ 4 / 8 = 2 by decide
  shape := rb_shape
  nw r hr := by
    rcases rb_regs r hr with rfl | ⟨h1, h2, -⟩ | h
    · exact (show 0x200FFE40 + 64 ≤ 2 ^ 64 by decide)
    · unfold NoWrap
      omega
    · exact (far_ro (S := S) hF hT hS h).1
  aligned := rows_aligned hF
  words := rb_words hF
  reads q hq := by
    obtain ⟨r, hr, hq⟩ := hq
    have hO : ∀ q, rbT.Out q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000 := fun q h => by
      have := rb_out h
      omega
    rcases rb_regs r hr with rfl | ⟨h1, h2, h3⟩ | h
    · exact .inl (frame_rows (o := 152) (n := 64) (by decide) (by decide) hq)
    · refine .inr ((reads_rows hF hT hS hO (.inl ⟨h1, h2, fun q ho hq => ?_⟩)).2 q hq)
      have h4 := rb_out ho
      have h5 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
    · exact .inr ((reads_rows hF hT hS hO (.inr h)).2 q hq)
  outNw := show 0x20004000 + 3072 ≤ 2 ^ 64 by decide
  outAl := show 0x20004000 % 8 = 0 by decide
  tls := index_at hF (data_rows itT) ProverAsm.Contract.Prove.EntryImage.scratch_mem
  dtp := (loader_at (m := mR G C) hF (data_rows itT) rfl).scratch
  cxa := (loader_at (m := mR G C) hF (data_rows itT) rfl).cxa
  small := by decide +kernel

/-! ## The jobs' preconditions -/

/-- The entry of a job's closure in this thread: RSP is the frame's base. -/
theorem lone_rows : rspOf (eR G C) = (cR G C S).fbase := by
  rw [base_rows]
  rfl

/-- **`BrAt` holds in this state**, for the claim of all tasks in this thread with a stack of `Sj` bytes. -/
theorem br_at_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {X : PubSite}
    (hX : (X.vtl, X.tramp) ∈ rowsVtables) {v : Arm} {e : BitVec 64} {Sj : Nat}
    (J : BrJob X (cR G C S) (brT v e) kb ka kf kr N0) (hSj : Sj + 1368 ≤ S) (hrt : (wrt 64).budget + 288 ≤ Sj)
    (hN0 : (wrt 64).budget + N0 + 208 ≤ Sj) :
    BrAt (loneDisp (wrt 64) Sj tbE (C scratchDtpoffLabel) (X.job (cR G C S)) cellW sT (scW C).lines (eR G C)
      (ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf)))
      (brT v e) kb ka kf kr N0 := by
  have hp : Pre X (cR G C S) := pre_rows hF hT hS (by omega) hX
  have hO : ∀ q, (brT v e).Out q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000 := fun q h => by
    have := br_out h
    omega
  have L : (cR G C S).Rec (brT v e).Out sT (scW C).lines (eR G C).dmem := Call.Rec.base hp
  exact J.lone L hp (out_rows hF hT hS hO) (out_ro_rows hF hX hO) hSj lone_rows (fun _ _ => rfl) hrt hN0

/-- **`RbAt` holds in this state**, for the claim of both batches in this thread. -/
theorem rb_at_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {Sj : Nat}
    (J : RbJob runSite (cR G C S) rbT kb ka kf kr kl N0) (hSj : Sj + 1368 ≤ S) (hrt : (wrt 64).budget + 448 ≤ Sj)
    (hN0 : (wrt 64).budget + N0 + 368 ≤ Sj) (hSf : 504 ≤ Sj) :
    RbAt (loneDisp (wrt 64) Sj tbE (C scratchDtpoffLabel) (runSite.job (cR G C S)) cellW sT (scW C).lines (eR G C)
      (ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf)))
      rbT kb ka kf kr kl N0 := by
  have hp : Pre runSite (cR G C S) := pre_rows hF hT hS (by omega) sites_mem.2.2
  have hO : ∀ q, rbT.Out q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20010000 := fun q h => by
    have := rb_out h
    omega
  have L : (cR G C S).Rec rbT.Out sT (scW C).lines (eR G C).dmem := Call.Rec.base hp
  exact J.lone L hp (out_rows hF hT hS hO) (out_ro_rows hF sites_mem.2.2 hO) hSj lone_rows (fun _ _ => rfl) hrt hN0 hSf

/-! ## The three dispatches -/

/-- A word of the frame, in the runtime's form. -/
theorem fr_word {o n : Nat} (h : UsizeAt (dR G C) (BitVec.ofNat 64 (0x200FFDA8 + o)) n) :
    WordAt (dR G C) ((cR G C S).fr o) 8 n := by
  rw [fr_rows]
  have h1 := ProverAsm.Witness.TranscriptTier.wordAt8 h.2
  rwa [show n.toUInt64.toNat = n from Nat.mod_eq_of_lt h.1] at h1

/-- **All premises of `br1_dispatch` on the state hold together**, for each stack from `608` to `65536` bytes. -/
theorem br1_premises_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (h608 : 608 ≤ S) {v : Arm}
    (hb : NativeRustcX64.Placed v.code kb) (ha : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (hL : RunLayersLive N0)
    (hent : Kraken.label! br1Site.tramp = Host.addrOf (kb + 0)) :
    BrPremises br1Site Br1Pre v S kb ka kf kr N0 :=
  ⟨cR G C S, _, mR G C, rfl, disp_rows hF hT hS h608 sites_mem.1 (fun q h => by
      have := br_out h
      omega),
    br_job hF hT hS hb ha hg hr hL hent (by decide) (by decide) (wd 85 (by decide)), rfl,
    ⟨fr_word (wd 81 (by decide)), fr_word (wd 82 (by decide)), fr_word (wd 86 (by decide))⟩⟩

/-- **All premises of `br2_dispatch` on the state hold together.** -/
theorem br2_premises_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (h608 : 608 ≤ S) {v : Arm}
    (hb : NativeRustcX64.Placed v.code kb) (ha : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (hL : RunLayersLive N0)
    (hent : Kraken.label! br2Site.tramp = Host.addrOf (kb + 0)) :
    BrPremises br2Site Br2Pre v S kb ka kf kr N0 :=
  ⟨cR G C S, _, mR G C, rfl, disp_rows hF hT hS h608 sites_mem.2.1 (fun q h => by
      have := br_out h
      omega),
    br_job hF hT hS hb ha hg hr hL hent (by decide) (by decide) (wd 84 (by decide)), rfl,
    ⟨rfl, fr_word (wd 81 (by decide)), fr_word (wd 83 (by decide)),
      fr_word ⟨itT.isLt, ent 6 (by decide)⟩, fr_word (wd 86 (by decide))⟩⟩

/-- **All premises of `run_dispatch` on the state hold together.** -/
theorem run_premises_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (h608 : 608 ≤ S)
    (hb : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb)
    (ha : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hl : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl) (hL : RunLayersLive N0)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0)) : RunPremises S kb ka kf kr kl N0 :=
  ⟨cR G C S, rbT, mR G C, disp_rows hF hT hS h608 sites_mem.2.2 (fun q h => by
      have := rb_out h
      omega),
    rb_job hF hT hS hb ha hg hr hl hL hent,
    ⟨fr_word (wd 82 (by decide)), fr_word (wd 86 (by decide))⟩⟩

end

end

#guard_axioms br_at_two
#guard_axioms rb_at_two
#guard_axioms br1_premises_two
#guard_axioms br2_premises_two
#guard_axioms run_premises_two

end ProverAsm.Witness.TwoState

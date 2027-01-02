import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Mem
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Reduction
import ProverAsm.Bus.X64.Kit
import ProverAsm.Witness.RowsL0Two
import ProverAsm.Heavy

/-!
# A call of `Witness::prove` with two threads

`keccak_call_two`: the whole entry of the Keccak reduction (`KeccakCall`, with the landed precondition `ProvePre` in it) holds at one state of the two-thread model host, for a reduction of one step whose column is the one that the
build writes. The pool is ready and has a second worker.

The model host has one library, which is code; the second thread and the ready pool are in the runtime's state. Nothing here uses where that code stands: the theorem is for each host with the addresses `HostFacts` and
`ThreadFacts`, and for each budget `B` of the library.
-/

namespace ProverAsm.Witness.KeccakTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (spillWord)
open ProverX64V3Clmul.Shim.ProveJoin.Rows (KeccakCall keccakNeed)

/-! ## The constants -/

/-- The labels of the constants and vtables that `Witness::prove` reads. -/
def constsK : List Label := [oneConst, spill32, spill16, SlotWeights.tableLabel, redLabel, permLabel] ++ FoldGroup.chunkCounts.map FoldGroup.maskLabel ++ [foldsVt, sumsVt, vVt]

/-- **The bytes that the call only reads**: its objects in `Area`, and the windows of these constants. -/
def ObjK (q : BitVec 64) : Prop :=
  ((0x20002000 ≤ q.toNat ∧ q.toNat < 0x20090000) ∨ (0x21000000 ≤ q.toNat ∧ q.toNat < 0x21800000)) ∨ ∃ l ∈ constsK, Win l q

theorem consts_place : ∀ l ∈ constsK, l ∈ proveLabels ∧ (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ readLabels := by decide +kernel

/-- The number in the first `n` bytes. -/
def valOf (n : Nat) (bs : List UInt8) : Nat := ((List.range n).map fun i ↦ (bs.getD i 0).toNat * 256 ^ i).sum

/-- The image has a table at the label `l` whose first `n` bytes are the number `v`. -/
def tableB (l : Label) (n v : Nat) : Bool := (proveImageAll.tables.find? fun t ↦ t.1 == l).any fun t ↦ decide (n ≤ t.2.length) && (valOf n t.2 == v)

theorem tables_const : tableB oneConst 16 1 = true ∧ tableB spill32 32 spill32Word = true ∧ tableB spill16 16 spillWord = true ∧ tableB SlotWeights.tableLabel 16 spillWord = true ∧
    tableB redLabel 16 spillWord = true ∧ tableB permLabel 512 permValue = true ∧ ∀ N ∈ FoldGroup.chunkCounts, tableB (FoldGroup.maskLabel N) 1 15 = true := by decide +kernel

theorem slots_const : ((foldsVt, 40, foldsTramp) : Label × Nat × Label) ∈ proveImageAll.slots ∧ (sumsVt, 40, sumsTramp) ∈ proveImageAll.slots ∧ (vVt, 40, vTramp) ∈ proveImageAll.slots := by decide +kernel

theorem slots_labels : ∀ s ∈ proveImageAll.slots, s.1 ∈ proveLabels := by decide +kernel

theorem got_sub : gotSyms.Sublist runtimeSyms := by decide

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- An object at a label of the image: no wrap, aligned, in the window. -/
theorem label_place (hF : HostFacts G C) {l : Label} (hl : l ∈ constsK) {n : Nat} (hn : n ≤ 0x4000) :
    NoWrap (addrOf l) n ∧ (addrOf l).toNat % 32 = 0 ∧ ∀ i < n, ObjK (addrOf l + BitVec.ofNat 64 i) := by
  have hp := (consts_place l hl).1
  have h := part_at hF hp (o := 0) (n := n) (by omega)
  have e : (addrOf l).toNat = idxAddr proveLabels l := (congrArg BitVec.toNat (BitVec.add_zero (addrOf l))).symm.trans h.1
  refine ⟨by unfold NoWrap; omega, ?_, fun i hi ↦ .inr ⟨l, hl, win_of0 hF hp hn (ProverAsm.Runtime.inRange_add hi)⟩⟩
  rw [e]
  unfold idxAddr
  omega

variable [End] {es : List Ent}

theorem const_at (hF : HostFacts G C) (hD : Data es) {l : Label} (hl : l ∈ constsK) {n v : Nat} (h : tableB l n v = true) (hn : n ≤ 0x4000) : ConstAt ObjK (dT G C es) l n v := by
  obtain ⟨p1, -, p3⟩ := label_place hF hl hn
  unfold tableB at h
  obtain ⟨t, hf⟩ : ∃ t, (proveImageAll.tables.find? fun t ↦ t.1 == l) = some t := Option.isSome_iff_exists.mp (by
    cases hf : proveImageAll.tables.find? fun t ↦ t.1 == l
    · rw [hf] at h
      exact absurd h Bool.false_ne_true
    · rfl)
  rw [hf, Option.any_some] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain rfl : t.1 = l := by simpa using List.find?_some hf
  have hb : HoldsAt (dT G C es) (addrOf t.1) t.2 := ((file_at hF hD).table t (List.mem_of_find?_eq_some hf)).1
  exact ⟨⟨ProverAsm.Witness.Commit.mapped_of hb n h.1, (ProverAsm.Witness.Commit.wordOf_base hb n h.1).trans h.2⟩, p1, p3⟩

theorem vt_at (hF : HostFacts G C) (hD : Data es) {l tramp : Label} (hl : l ∈ constsK) (h : (l, 40, tramp) ∈ proveImageAll.slots) : ProveVt ObjK (dT G C es) l tramp := by
  obtain ⟨p1, -, p3⟩ := label_place hF hl (n := 48) (by decide)
  have hv : ∀ v ∈ [(l, tramp)], (v.1, 40, v.2) ∈ proveImageAll.slots := fun v hv ↦ by
    rw [List.mem_singleton.mp hv]
    exact h
  have hw := vtables_at (G := G) (C := C) hF hD hv (v := (l, tramp)) (List.mem_singleton.mpr rfl)
  exact ⟨hw, p1, p3⟩

/-! ## The call -/

/-- **The registers and the memory at the call.** -/
def mK (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x22000008, rdi := 0x20001000, rsi := 0x20002000, rdx := 0x20090000, rcx := 0x20040000, r8 := 0x8000, r9 := 0x20004000 }
  dmem := dT G C entK

/-- **The call**, with `B` bytes of stack for the library and `S` for the function's callees. -/
def callK (B S : Nat) (G C : Label → Nat) : Call where
  rt := (wrt B).unmapped InHole
  S := S
  σ := sK
  X := dispK C
  Sc := 160
  lines := (scW C).lines
  Rd := ObjK
  w := wV
  committed := colV
  output := outV
  sp := spongeZ
  pf := []
  os := []
  h := ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩
  m0 := mK G C

omit [Kraken.Labels] [End] in
theorem stack_keccak {m : MachineData} {n : Nat} (hm : rspOf m = BitVec.ofNat 64 0x22000008) (h : n ≤ 0x100000) : StackAt m n 0x21F00000 0x22000008 := ⟨hm, by omega, by decide, by decide⟩

omit [End] in
/-- A read byte by address. -/
theorem obj_at (hF : HostFacts G C) {q : BitVec 64} (h : ObjK q) :
    ((0x20002000 ≤ q.toNat ∧ q.toNat < 0x20090000) ∨ (0x21000000 ≤ q.toNat ∧ q.toNat < 0x21800000)) ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) :=
  h.imp_right fun ⟨_, _, h⟩ ↦ win_low hF h

theorem obj_shared (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64} (h : ObjK q) : ¬ (dispK C).Shared (scW C).lines (dT G C es) q := by
  rcases h with h | ⟨l, hl, h⟩
  · exact area_shared hF hT hD (by unfold Area; omega)
  · exact win_shared hF hT hD (consts_place l hl).2 h

omit [Kraken.Labels] [End] in
theorem not_in {A n : Nat} {q : BitVec 64} (hA : A + n < 2 ^ 64) (h : q.toNat < A ∨ A + n ≤ q.toNat) : ¬ InRange (BitVec.ofNat 64 A) n q := fun hq ↦ by
  have := rgN hq hA
  omega

theorem entry_two (hF : HostFacts G C) (hT : ThreadFacts C) {B S : Nat} (hS : 4096 ≤ S) (hS' : S + proveFrame ≤ 0x100000) : Entry (callK B S G C) := by
  have hD := data_keccak
  have hs : StackAt (mK G C) (S + proveFrame) 0x21F00000 0x22000008 := stack_keccak rfl hS'
  have hrt : RtPre ((wrt B).unmapped InHole) (S + proveFrame) sK (mK G C) := rtPre_unmapped (rt := wrt B) (hs.rtPre hF hD rfl) (none_hole hD)
  obtain ⟨hdisp, hth⟩ := disp_two hF hT hD
  have hsub := hs.sub
  have t := tables_const
  have mem : ∀ {l : Label}, l ∈ constsK → l ∈ constsK := id
  have rng : ∀ {A n}, 0x20002000 ≤ A → A + n ≤ 0x20090000 → AllIn ObjK A n := fun h1 h2 q h3 h4 ↦ .inl (.inl ⟨by omega, by omega⟩)
  have rng' : AllIn ObjK 0x21000000 2560000 := fun q h3 h4 ↦ .inl (.inr ⟨h3, by omega⟩)
  have stk : ∀ q, scratchRet (mK G C) (S + proveFrame) q → 0x21F00000 ≤ q.toNat ∧ q.toNat < 0x22000010 := fun q h ↦ hs.inside h
  have out : ∀ {q : BitVec 64}, InRange (BitVec.ofNat 64 0x20001000) 48 q → 0x20001000 ≤ q.toNat ∧ q.toNat < 0x20001030 := fun h ↦ rgN h (by decide)
  have tr : ∀ {q : BitVec 64}, InRange (BitVec.ofNat 64 0x20090000) 288 q → 0x20090000 ≤ q.toNat ∧ q.toNat < 0x20090120 := fun h ↦ rgN h (by decide)
  have hrcw : ∀ {q}, InRange TranscriptTier.rcAddr TranscriptTier.rcSize q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun h ↦ ((still_rc hF).2.2 _ h).1
  have hrcp := still_rc hF
  have hown : ∀ {q : BitVec 64}, sK.own q → (0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∨ 2 ^ 62 ≤ q.toNat := own_kinds
  have hrcShared : ∀ {q}, InRange TranscriptTier.rcAddr TranscriptTier.rcSize q → ¬ (dispK C).Shared (scW C).lines (dT G C entK) q := fun h ↦
    win_shared hF hT hD rc_apart (win_of0 hF (table_label rc_table) (by decide) h)
  exact {
    rt := hrt
    big := by show 8 ≤ S; omega
    df := rfl
    rsp16 := by show (BitVec.ofNat 64 0x22000008).toNat % 16 = 8; decide
    got := (ProverAsm.Bus.X64.gotAt_of_regions hrt (rs := []) ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩ got_sub).1
    shape := by show wV.shape.Valid; rw [wV_shape]; exact validV
    inst := by show outV.instance.length = wV.shape.nLog; rw [wV_shape]; exact length_inst
    bws := by show (Array.replicate 4096 (1 : E)).size = 64 * 2 ^ LeanVM.log2Ceil (25 * (24 / wV.shape.depth)); rw [wV_shape, Array.size_replicate]; decide +kernel
    block := by show colV.size = 2 ^ (wV.shape.nLog + LeanVM.log2Ceil (25 * (24 / wV.shape.depth))); rw [wV_shape, colV_size]; decide +kernel
    ps := state_at
    witness := witness_at (rng (by decide) (by decide)) (rng (by decide) (by decide)) rng'
    committed := ⟨by show (0x8000#64).toNat = colV.size; rw [colV_size]; decide, column_at (rng (by decide) (by decide))⟩
    output := output_at (rng (by decide) (by decide)) (rng (by decide) (by decide)) (rng (by decide) (by decide)) (rng (by decide) (by decide))
    objs := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨by show NoWrap (BitVec.ofNat 64 0x20002000) 88; unfold NoWrap; decide, fun i (hi : i < 88) ↦ ?_⟩
        have e : ((BitVec.ofNat 64 0x20002000) + BitVec.ofNat 64 i).toNat = 0x20002000 + i := nat_add (by omega)
        exact ⟨.inl (.inl ⟨by show _ ≤ ((BitVec.ofNat 64 0x20002000) + BitVec.ofNat 64 i).toNat; omega, by show ((BitVec.ofNat 64 0x20002000) + BitVec.ofNat 64 i).toNat < _; omega⟩), dT_some hD (by show ((BitVec.ofNat 64 0x20002000) + BitVec.ofNat 64 i).toNat < _; omega)⟩
      · obtain rfl := List.mem_singleton.mp hr
        refine ⟨by show NoWrap (BitVec.ofNat 64 0x20004000) 96; unfold NoWrap; decide, fun i (hi : i < 96) ↦ ?_⟩
        have e : ((BitVec.ofNat 64 0x20004000) + BitVec.ofNat 64 i).toNat = 0x20004000 + i := nat_add (by omega)
        exact ⟨.inl (.inl ⟨by show _ ≤ ((BitVec.ofNat 64 0x20004000) + BitVec.ofNat 64 i).toNat; omega, by show ((BitVec.ofNat 64 0x20004000) + BitVec.ofNat 64 i).toNat < _; omega⟩), dT_some hD (by show ((BitVec.ofNat 64 0x20004000) + BitVec.ofNat 64 i).toNat < _; omega)⟩
    outMap := dT_mapped (A := 0x20001000) hD (by decide)
    psMap := dT_mapped (A := 0x20090000) hD (by decide)
    gotApart := ⟨got_free hF fun q hq ↦ by have := out hq; omega, got_free hF fun q hq ↦ by have := tr hq; omega⟩
    rc := rc_at hF hD
    apart := by
      have e0 : (BitVec.ofNat 64 0x20001000).toNat = 0x20001000 := rfl
      have e1 : (BitVec.ofNat 64 0x20090000).toNat = 0x20090000 := rfl
      have h0 := hs.room
      obtain ⟨c1, c2, -⟩ := hrcp
      have hx : proveFrame = 2000 := rfl
      show ProverAsm.Statement.TranscriptTier.Disjoint [(rspOf (mK G C) - BitVec.ofNat 64 (S + proveFrame), S + proveFrame + 8), (BitVec.ofNat 64 0x20001000, 48), (TranscriptTier.rcAddr, TranscriptTier.rcSize), (BitVec.ofNat 64 0x20090000, 288)]
      unfold ProverAsm.Statement.TranscriptTier.Disjoint
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true, NoWrap, Apart, hsub, e0, e1, IsEmpty.forall_iff, implies_true]
      dsimp only at c1 c2
      omega
    outOwn := fun q h ho ↦ by
      have h1 := hown ho
      rcases h with h | h | h
      · have := out h
        omega
      · have := hrcw h
        omega
      · have := tr h
        omega
    rd := fun q h ↦ by
      have hq := obj_at hF h
      refine ⟨fun ho ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun ⟨b, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩
      · have := hown ho
        omega
      · have := stk q hk
        omega
      · have := out hk
        omega
      · have := tr hk
        omega
    rdMap := fun q h ↦ dT_some hD (by have := obj_at hF h; omega)
    pool := fun h ↦ ⟨_, _, (hdisp.pool h).pool⟩
    disp := hdisp
    stackX := fun q h ↦ area_shared hF hT hD (hs.area h)
    there := fun _ ↦ hth
    objX := fun q h ↦ by
      rcases h with h | h | h | ⟨b, hb, _⟩
      · have := out h
        exact area_shared hF hT hD (by unfold Area; omega)
      · exact hrcShared h
      · have := tr h
        exact area_shared hF hT hD (by unfold Area; omega)
      · exact absurd hb List.not_mem_nil
    rdX := fun q h ↦ ⟨obj_shared hF hT hD h, got_free hF fun p hp ↦ by obtain rfl := byte_one hp; have := obj_at hF h; omega⟩
    one := const_at hF hD (by decide +kernel) t.1 (by decide)
    s32 := by
      have hl : spill32 ∈ constsK := by decide +kernel
      obtain ⟨h1, h2, h3⟩ := const_at hF hD hl t.2.1 (by decide)
      refine ⟨⟨h1, h2, fun i hi ↦ ?_⟩, (label_place hF hl (n := 32) (by decide)).2.1⟩
      have h := h3 i hi
      have hq := obj_at hF h
      refine ⟨fun ho ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun ⟨b, hb, _⟩ ↦ absurd hb List.not_mem_nil, fun hw ↦ obj_shared hF hT hD h (.inl hw), got_free hF fun p hp ↦ by obtain rfl := byte_one hp; omega⟩
      · have := hown ho
        omega
      · have := stk _ hk
        omega
      · have := out hk
        omega
      · have := tr hk
        omega
    s16 := ⟨const_at hF hD (by decide +kernel) t.2.2.1 (by decide), by have := (label_place hF (l := spill16) (n := 16) (by decide +kernel) (by decide)).2.1; omega⟩
    table := ⟨const_at hF hD (by decide +kernel) t.2.2.2.1 (by decide), by have := (label_place hF (l := SlotWeights.tableLabel) (n := 16) (by decide +kernel) (by decide)).2.1; omega⟩
    eqStack := by
      show SlotWeights.frameBytes + ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor wV.shape.nLog 160 ≤ S
      rw [wV_shape]
      exact Nat.le_trans (by decide) hS
    hSc := Nat.le_refl _
    nLog59 := by show wV.shape.nLog < 59; rw [wV_shape]; decide
    t220 := ⟨const_at hF hD (by decide +kernel) t.2.2.2.2.1 (by decide), by have := (label_place hF (l := redLabel) (n := 16) (by decide +kernel) (by decide)).2.1; omega⟩
    perm := const_at hF hD (by decide +kernel) t.2.2.2.2.2.1 (by decide)
    masks := fun N hN ↦ const_at hF hD (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hN))) (t.2.2.2.2.2.2 N hN) (by decide)
    vt := vt_at hF hD (by decide +kernel) slots_const.1
    vtS := vt_at hF hD (by decide +kernel) slots_const.2.1
    vtV := vt_at hF hD (by decide +kernel) slots_const.2.2 }

/-- **The image is off all that the call writes.** -/
theorem image_off {m : MachineData} (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) (hm : m.dmem = dT G C es) {n A P : Nat} (hs : StackAt m n 0x21F00000 0x22000008) (hA : 0x20000000 ≤ A ∧ A < 0x28000000) (hP : 0x20000000 ≤ P ∧ P < 0x28000000) :
    ProverX64V3Clmul.Shim.ProveJoin.Rows.ImageOff sK (dispK C) (scW C).lines n (BitVec.ofNat 64 P) [(BitVec.ofNat 64 A, 48)] ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩ m := by
  rw [ProverX64V3Clmul.Shim.ProveJoin.Rows.ImageOff, hm]
  refine ⟨file_at hF hD, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
  have hlt := (fixed_off hF hr hq).1
  refine ⟨dT_some hD (by omega), fun ho ↦ ?_, fun h ↦ ?_, fun ⟨b, hb, h⟩ ↦ ?_, not_in (by show P + 288 < 2 ^ 64; omega) (.inl (by omega)), fun ⟨b, hb, _⟩ ↦ absurd hb List.not_mem_nil, fixed_write hF hT hD hr hq⟩
  · have := own_kinds ho
    omega
  · have := hs.inside h
    omega
  · obtain rfl := List.mem_singleton.mp hb
    exact not_in (by omega) (.inl (by omega)) h

/-- **The entry of the Keccak reduction with two threads**: every clause of `KeccakCall` at one state, for one step. -/
theorem keccak_call_two (hF : HostFacts G C) (hT : ThreadFacts C) {B S : Nat} (hS : 4096 ≤ S) (hS' : S + proveFrame ≤ 0x100000) :
    KeccakCall ((wrt B).unmapped InHole) (S + proveFrame) tbP cellW (C scratchDtpoffLabel) 1 colV (callK B S G C) where
  pre := entry_two hF hT hS hS'
  sizes := ⟨rfl, rfl⟩
  witness := ⟨rfl, rfl⟩
  column := ⟨inputsV, rfl, colV_written⟩
  weights := length_weights
  image := image_off hF hT data_keccak rfl (A := 0x20001000) (P := 0x20090000) (stack_keccak rfl hS') (by decide) (by decide)
  link := link_ok hF
  index := (loader_at (m := mK G C) hF data_keccak rfl).tls
  vts s hs := by
    have h := part_at hF (slots_labels s hs) (o := 0) (n := 48) (by omega)
    have e : (addrOf s.1).toNat = idxAddr proveLabels s.1 := (congrArg BitVec.toNat (BitVec.add_zero (addrOf s.1))).symm.trans h.1
    unfold NoWrap
    omega
  threads := fun i hi q h ⟨r, hr, hq⟩ ↦ by
    have h1 := (fixed_off hF hr hq).1
    have h2 := ProverAsm.Witness.TwoState.tls_at hT hi h
    omega
  ready := ready_two hF hT data_keccak
  inTask := by
    rw [tb_eq]
    exact ⟨ProverX64V3Clmul.Mle.FillTab.mleDisp_it .., (index_args hF hT data_keccak).2⟩
  thread := ⟨tb_eq.symm, rfl, rfl⟩
  hole := hole_unmapped data_keccak
  dtpoff := (loader_at (m := mK G C) hF data_keccak rfl).scratch
  atexit := (loader_at (m := mK G C) hF data_keccak rfl).cxa
  ground := rfl
  few := by show FewThreads 2; unfold FewThreads; decide
  proof := by show ([] : List UInt8).length < 2 ^ 31; decide

end

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.entry_two
#guard_axioms ProverAsm.Witness.KeccakTwo.keccak_call_two

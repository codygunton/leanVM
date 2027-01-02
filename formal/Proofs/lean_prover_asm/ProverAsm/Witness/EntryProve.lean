module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Witness.EntryLoaded
public import ProverAsm.Witness.ImageProveContent
public import ProverAsm.Contract.Prove.ReadyState
public import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverX64V3Clmul.Shim.Main
import ProverAsm.Heavy
public meta import ProverAsm.Contract.Prove.ImageListsAll

/-!
# The clauses at Prove's entry, for its whole image

`EntryClauses`: the clauses of `EntryImagePre` at given witnesses, with the 14 contracts of the C library in the place
of all contracts. `EntryClauses.entryImagePre` says what is missing: `RuntimeContracts` at the same witnesses gives
`EntryImagePre`.

`entry_clauses`: all these clauses hold together for `proveImageAll`, on each host with the facts of `HostFacts`: the
labels' addresses, the 14 contracts and the runtime's offset. The host of all pinned functions has them
(`Witness/Place/Entry.lean`). `entry_ready`: the statics are ready there (`ReadyState`, before the pool's first use).

The memory is that of `EntryLoaded` from the heap on, and new below it and in the thread's block: the GOT slots with
their functions, the image's windows with `proveImageAll`'s bytes, and zeros. The zeros give two statics a value that
the clauses allow and that is not the file's: `DEVICE` is `0` in place of `3`, and `DLSYM` is `0` in place of `1`. A GOT
slot of a function that the host does not place holds that label's address, and nothing here speaks of a call to it.
-/

namespace ProverAsm.Witness.EntryProve

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.EntryLoaded (dm mE argR stackE bytE wInput retE nat_ofNat nat_add no_buf not_own dm_get)
open ProverAsm.Statement (Input InputAt OutputAt)

attribute [local instance] ProverAsm.Runtime.LibcWitness.host

@[expose] public section

/-! ## The clauses -/

/-- **`EntryImagePre`'s clauses at given witnesses**, with `CContracts` for `RuntimeContracts`, and the process before
its first call (`ProcessStart`). -/
structure EntryClauses [Host] (I : Image) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off S n unit : Nat)
    (x : Input) (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) (ret : Int64) : Prop where
  input : InputAt R m.dmem (reg m .rdi) x
  output : OutputAt m.dmem (reg m .rsi) buf cap unit
  stack : StackOk m n
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  ret : BytesAt m.dmem (rspOf m) (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec ret.toBitVec))
  fits : RuntimeFits rt S
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  contracts : CContracts rt S tb
  pre : RtPre rt S σ m
  ownEq : own = σ.own
  image : LoadedImage I σ tb off n unit R buf cap m
  start : ProcessStart σ tb off m.dmem
  areas : ∀ p, R p → ¬ InRange (reg m .rsi) 32 p ∧ ¬ InRange buf (unit * cap) p ∧
    ¬ InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) p ∧ ¬ own p
  outp : ∀ p, InRange (reg m .rsi) 32 p → ¬ InRange buf (unit * cap) p ∧
    ¬ InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) p ∧ ¬ own p
  buffer : ∀ p, InRange buf (unit * cap) p → ¬ InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) p ∧ ¬ own p
  hole : HoleUnmapped m.dmem

/-- **What `EntryImagePre` asks beside these clauses**: `RuntimeContracts` at the same witnesses. -/
theorem EntryClauses.entryImagePre [Host] {I : Image} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64}
    {off S Sw n unit : Nat} {x : Input} {R own : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData}
    {ret : Int64} (h : EntryClauses I rt σ tb cell off S n unit x R own buf cap m ret)
    (hc : RuntimeContracts rt S Sw tb cell off) : EntryImagePre I S Sw n unit x R own buf cap m ret :=
  ⟨h.input, h.output, h.stack, h.align, h.df, h.ret, ⟨rt, σ, tb, cell, off, ⟨hc, h.pre, h.ownEq⟩, h.image⟩, h.areas,
    h.outp, h.buffer, h.hole⟩

/-! ## The facts on the host -/

/-- The labels with a GOT slot. -/
def slotLabels : List Label := (proveImageAll.got ++ proveImageAll.weak) ++ runtimeSyms

/-- **The host's addresses**: the image's labels in their windows, the GOT slots at `G` and the thread-locals' offsets
at `C`; the jump tables' targets are near, and `__cxa_thread_atexit_impl` is linked. -/
structure HostFacts [Kraken.Labels] (G C : Label → Nat) : Prop where
  data : ∀ l ∈ proveLabels, addrOf l = BitVec.ofNat 64 (idxAddr proveLabels l)
  few : proveLabels.length ≤ 4096
  slot : ∀ l ∈ slotLabels, gotAddr l = BitVec.ofNat 64 (G l) ∧ 160 ≤ G l ∧ G l + 8 ≤ 4744
  slots : ∀ a ∈ slotLabels, ∀ b ∈ slotLabels, a = b ∨ G a + 8 ≤ G b ∨ G b + 8 ≤ G a
  cell : ∀ c ∈ proveImageAll.locals, addrOf c.1 = BitVec.ofNat 64 (C c.1) ∧ C c.1 + c.2 ≤ 160
  cells : ∀ a ∈ proveImageAll.locals, ∀ b ∈ proveImageAll.locals, a ≠ b →
    C a.1 + a.2 ≤ C b.1 ∨ C b.1 + b.2 ≤ C a.1
  near : ∀ j ∈ proveImageAll.jumps, ∀ l ∈ j.2, (addrOf l).toNat < 2 ^ 31
  cxa : CxaThreadAtexitLinked

theorem syms_got : ∀ b ∈ runtimeSyms, b ∉ proveImageAll.got ++ proveImageAll.weak := by heavy_decide

theorem syms_nodup : runtimeSyms.Nodup := by heavy_decide

/-! ## The memory -/

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- The byte at `i` of the GOT: a slot holds the address of its label. -/
def slotByte (G : Label → Nat) (i : Nat) : UInt8 :=
  match slotLabels.find? fun l ↦ decide (G l ≤ i) && decide (i < G l + 8) with
  | some l => UInt8.ofNat ((addrOf l).toNat / 256 ^ (i - G l))
  | none => 0

/-- The memory's bytes. In the thread's block, `SCRATCH`'s buffer is the dangling `0x40`. -/
def bytP (G C : Label → Nat) (i : Nat) : UInt8 :=
  if i < 0x10000000 then
    if 0x1000000 ≤ i ∧ i < 0x1000000 + 0x4000 * proveLabels.length then
      imgByte proveLabels (ImageWindows.pieces proveImageAll) i
    else slotByte G i
  else if 0x30000000 ≤ i ∧ i < 0x31000000 then
    if i = 0x30000000 + C scratchDtpoffLabel + 16 then 0x40 else 0
  else bytE i

/-- The entry's data memory: every byte below `0x40001000`. -/
def dP (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (bytP G C) 0x40001000

omit [Kraken.Labels] in
/-- The low end of the stack of `n` bytes. -/
theorem stack_low {n : Nat} (hn : n ≤ 0x4000) :
    0x40000008#64 - BitVec.ofNat 64 n = BitVec.ofNat 64 (0x40000008 - n) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_sub, nat_ofNat (by omega), nat_ofNat (by omega), nat_ofNat (by omega)]
  omega

/-- The entry's state: `EntryLoaded`'s with this memory. -/
def mP (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x28000000, rsi := 0x28000300 }
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp
  dmem := dP G C

theorem dP_get (p : BitVec 64) :
    (dP G C).get? p = if p.toNat < 0x40001000 then some (bytP G C p.toNat) else none := by
  rw [dP, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem dP_at {A : Nat} (h : A < 0x40001000) : (dP G C).get? (BitVec.ofNat 64 A) = some (bytP G C A) := by
  rw [dP_get, nat_ofNat (by omega), ite_eq_left h]

theorem dP_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dP G C) (BitVec.ofNat 64 A) n := fun i hi => by
  rw [← BitVec.ofNat_add, dP_at (by omega)]
  rfl

/-- The stack below the return address is mapped. -/
theorem stack_ok {n : Nat} (hn : n ≤ 0x4000) : StackOk (mP G C) n := by
  have e : rspOf (mP G C) - BitVec.ofNat 64 n = BitVec.ofNat 64 (0x40000008 - n) := stack_low hn
  have hm : Mapped (dP G C) (BitVec.ofNat 64 (0x40000008 - n)) (n + 8) := dP_mapped (by omega)
  refine ⟨Nat.le_trans hn (show 0x4000 ≤ (0x40000008#64).toNat by decide),
    show (0x40000008#64).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩
  rw [e]
  exact hm

/-- From the heap on, and off the thread's block, the memory is `EntryLoaded`'s. -/
theorem dP_far {p : BitVec 64} (h : 0x10000000 ≤ p.toNat) (h' : p.toNat < 0x30000000 ∨ 0x31000000 ≤ p.toNat) :
    (dP G C).get? p = dm.get? p := by
  have e : bytP G C p.toNat = bytE p.toNat := by
    unfold bytP
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [dP_get, dm_get, e]

theorem holds (hF : HostFacts G C) : Holds proveLabels (ImageWindows.pieces proveImageAll) (dP G C) := fun a h1 h2 => by
  have hn := hF.few
  have e : bytP G C a = imgByte proveLabels (ImageWindows.pieces proveImageAll) a := by
    unfold bytP
    rw [ite_eq_left (by omega), ite_eq_left ⟨h1, h2⟩]
  rw [dP_at (by omega), e]

/-- **Each GOT slot holds its function's address.** -/
theorem slot_word (hF : HostFacts G C) {l : Label} (hl : l ∈ slotLabels) :
    ProverAsm.Runtime.WordAt (dP G C) (gotAddr l) 8 (addrOf l).toNat := by
  obtain ⟨e, h1, h2⟩ := hF.slot l hl
  rw [e]
  refine wordAt_of_digits (BitVec.isLt _) fun i hi => ?_
  rw [← BitVec.ofNat_add, dP_at (by omega)]
  refine congrArg some ?_
  unfold bytP
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  unfold slotByte
  cases hf : slotLabels.find? fun l' ↦ decide (G l' ≤ G l + i) && decide (G l + i < G l' + 8) with
  | none =>
    refine absurd ?_ (List.find?_eq_none.mp hf l hl)
    show (decide (G l ≤ G l + i) && decide (G l + i < G l + 8)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  | some l' =>
    have hc : (decide (G l' ≤ G l + i) && decide (G l + i < G l' + 8)) = true :=
      List.find?_some (p := fun l' ↦ decide (G l' ≤ G l + i) && decide (G l + i < G l' + 8)) hf
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    have he : l' = l := (hF.slots l' (List.mem_of_find?_eq_some hf) l hl).resolve_right (by omega)
    show UInt8.ofNat ((addrOf l').toNat / 256 ^ (G l + i - G l')) = _
    rw [he, Nat.add_sub_cancel_left]

omit [Kraken.Labels] in
/-- Bytes that are all `0`. -/
theorem zero_word {d : DataMem} {a : BitVec 64} {n : Nat} (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    ProverAsm.Runtime.WordAt d a n 0 := wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi =>
  (h i hi).trans (congrArg (fun k ↦ some (UInt8.ofNat k)) (Nat.zero_div (256 ^ i)).symm)

/-- The labels of the pieces with bytes. -/
def pieceLabels : List Label :=
  proveImageAll.tables.map (·.1) ++ (proveImageAll.parts.map (·.1) ++ (proveImageAll.slots.map (·.1) ++
    (proveImageAll.jumps.map (·.1) ++ proveImageAll.onces.map (·.1))))

omit [Kraken.Labels] in
theorem piece_label {p : Piece} (hp : p ∈ ImageWindows.pieces proveImageAll) : p.label ∈ pieceLabels := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine List.mem_append_right _ ?_
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine List.mem_append_right _ ?_
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine List.mem_append_right _ ?_
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- The labels whose bytes must be `0`: the `tls_index`es and some statics. -/
def zeroLabels : List Label :=
  proveImageAll.tls ++ [globalPanicCountLabel, envLockLabel, minStackDlsymLabel, spawnMinLabel, hrkAvail, hrkInsecure,
    hrkDevice]

omit [Kraken.Labels] in
/-- No piece has one of these labels. -/
theorem zero_off : ∀ k ∈ zeroLabels.map NativeRustc.ElfWitness.labelKey,
    k ∉ pieceLabels.map NativeRustc.ElfWitness.labelKey := by heavy_decide

omit [Kraken.Labels] in
theorem zero_labels : ∀ l ∈ zeroLabels, l ∈ proveLabels := fun l hl => by
  rcases List.mem_append.mp hl with hl | hl
  · exact fixed_labels (List.mem_append_right _ hl)
  · have hs : ∀ l ∈ [globalPanicCountLabel, envLockLabel, minStackDlsymLabel, spawnMinLabel, hrkAvail, hrkInsecure,
        hrkDevice], l ∈ readyStatics.map (·.1) := by decide +kernel
    obtain ⟨s, h, rfl⟩ := List.mem_map.mp (hs l hl)
    exact static_labels (proveImageAll_statics.statics s h)

omit [Kraken.Labels] in
/-- The window and the place in it, from the address. -/
theorem window {b m k j : Nat} (hj : j < m) : (b + m * k + j - b) / m = k ∧ (b + m * k + j - b) % m = j := by
  have h0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have e : b + m * k + j - b = m * k + j := by rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [e, Nat.mul_add_div h0, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact ⟨Nat.add_zero k, rfl⟩

/-- A label with no piece has the bytes `0`. -/
theorem img_zero {L : List Label} {P : List Piece} {l : Label} (hl : l ∈ L) (hP : ∀ q ∈ P, q.label ≠ l) {j : Nat}
    (hj : j < 0x4000) : imgByte L P (0x1000000 + 0x4000 * L.idxOf l + j) = 0 := by
  obtain ⟨e1, e2⟩ := window (b := 0x1000000) (k := L.idxOf l) hj
  unfold imgByte
  rw [e1, e2, getD_idxOf hl]
  cases hf : P.find? (covers l j) with
  | none => rfl
  | some q => exact absurd (covers_iff.mp (List.find?_some hf)).1 (hP q (List.mem_of_find?_eq_some hf))

/-- The words of such a label are `0`. -/
theorem zero_img {L : List Label} {P : List Piece} {d : DataMem} (h : Holds L P d) {l : Label} (hl : l ∈ L)
    (hP : ∀ q ∈ P, q.label ≠ l) {o n : Nat} (hn : o + n ≤ 0x4000) :
    ProverAsm.Runtime.WordAt d (BitVec.ofNat 64 (idxAddr L l) + BitVec.ofNat 64 o) n 0 := zero_word fun i hi => by
  have hx := List.idxOf_lt_length_of_mem hl
  have e : idxAddr L l + o + i = 0x1000000 + 0x4000 * L.idxOf l + (o + i) := Nat.add_assoc _ _ _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, e, h _ (by omega) (by omega)]
  exact congrArg some (img_zero hl hP (by omega))

/-- **The bytes of such a label are `0`.** -/
theorem zero_at (hF : HostFacts G C) {l : Label} (hl : l ∈ zeroLabels) {o n : Nat} (hn : o + n ≤ 0x4000) :
    ProverAsm.Runtime.WordAt (dP G C) (addrOf l + BitVec.ofNat 64 o) n 0 := by
  rw [hF.data l (zero_labels l hl)]
  exact zero_img (holds hF) (zero_labels l hl) (fun q hq e => not_mem_of_keys zero_off hl (e ▸ piece_label hq)) hn

/-- `zero_at` at the label itself. -/
theorem zero_at0 (hF : HostFacts G C) {l : Label} (hl : l ∈ zeroLabels) {n : Nat} (hn : n ≤ 0x4000) :
    ProverAsm.Runtime.WordAt (dP G C) (addrOf l) n 0 := by
  have h := zero_at hF hl (o := 0) (n := n) (by omega)
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at h

/-! ## The thread's block -/

/-- The thread's block. -/
abbrev tbP : BitVec 64 := BitVec.ofNat 64 tlsBase

theorem cell_addr (hF : HostFacts G C) {c : Label × Nat} (hc : c ∈ proveImageAll.locals) :
    tbP + addrOf c.1 = BitVec.ofNat 64 (0x30000000 + C c.1) := by
  rw [(hF.cell c hc).1, show tbP = BitVec.ofNat 64 0x30000000 from rfl, ← BitVec.ofNat_add]

/-- The bytes of the thread's block, `SCRATCH`'s one aside, are `0`. -/
theorem tls_zero {A n : Nat} (h : 0x30000000 ≤ A ∧ A + n ≤ 0x31000000)
    (h' : A + n ≤ 0x30000000 + C scratchDtpoffLabel + 16 ∨ 0x30000000 + C scratchDtpoffLabel + 16 < A) :
    ProverAsm.Runtime.WordAt (dP G C) (BitVec.ofNat 64 A) n 0 := zero_word fun i hi => by
  rw [← BitVec.ofNat_add, dP_at (by omega)]
  refine congrArg some ?_
  unfold bytP
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]

omit [Kraken.Labels] in
theorem locals_ne : ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (workerIdDtpoffLabel, 8) ∧
    ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (inTaskDtpoffLabel, 1) ∧
    ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (spawnHooksDtpoffLabel, 16) := by heavy_decide

/-- A thread-local besides `SCRATCH` is `0`. -/
theorem cell_zero (hF : HostFacts G C) {l : Label} {k : Nat} (hc : (l, k) ∈ proveImageAll.locals)
    (hne : ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (l, k)) {o n : Nat} (hn : o + n ≤ k) :
    ProverAsm.Runtime.WordAt (dP G C) (tbP + addrOf l + BitVec.ofNat 64 o) n 0 := by
  have hs := proveImageAll_statics.scratch
  have h1 : C l + k ≤ 160 := (hF.cell _ hc).2
  have h2 : C scratchDtpoffLabel + 40 ≤ C l ∨ C l + k ≤ C scratchDtpoffLabel := hF.cells _ hs _ hc hne
  have e : tbP + addrOf l = BitVec.ofNat 64 (0x30000000 + C l) := cell_addr hF hc
  rw [e, ← BitVec.ofNat_add]
  exact tls_zero (by omega) (by omega)

theorem cell_zero0 (hF : HostFacts G C) {l : Label} {k : Nat} (hc : (l, k) ∈ proveImageAll.locals)
    (hne : ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (l, k)) :
    ProverAsm.Runtime.WordAt (dP G C) (tbP + addrOf l) k 0 := by
  have h := cell_zero hF hc hne (o := 0) (n := k) (by omega)
  rwa [show tbP + addrOf l + BitVec.ofNat 64 0 = tbP + addrOf l from BitVec.add_zero _] at h

/-! ## The five parts of the image -/

theorem windows (hF : HostFacts G C) :
    Windows (labels proveImageAll) (proveImageAll.got ++ proveImageAll.weak) (idxAddr proveLabels)
      (fun _ ↦ 0x4000) G 160 4744 :=
  idxWindows (Nat.le_trans hF.few (by decide)) (by decide) hF.data hF.slot fun a ha b hb =>
    (hF.slots a (List.mem_append_left _ ha) b (List.mem_append_right _ hb)).resolve_left fun he =>
      syms_got b hb (he ▸ ha)

theorem link_ok (hF : HostFacts G C) : LinkOk proveImageAll := linkOk (windows hF) prove_fits

theorem loader_at (hF : HostFacts G C) : LoaderAt proveImageAll (C scratchDtpoffLabel) (mP G C) where
  got _ hl := slot_word hF (List.mem_append_left _ (List.mem_append_left _ hl))
  weak _ hl := Or.inl (slot_word hF (List.mem_append_left _ (List.mem_append_right _ hl)))
  tls _ hl := zero_at hF (List.mem_append_left _ hl) (o := 8) (n := 8) (by decide)
  scratch := (hF.cell _ proveImageAll_statics.scratch).1.symm
  cxa := hF.cxa

/-- A region of the image is among the GOT slots or in the windows. -/
theorem region_at (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed ++ proveImageAll.writable) :
    ∃ A, r.1 = BitVec.ofNat 64 A ∧ A + r.2 ≤ 0x5000000 := by
  have hn := hF.few
  have key : ∀ l ∈ labels proveImageAll, Inside (idxAddr proveLabels) (fun _ ↦ 0x4000) l r →
      ∃ A, r.1 = BitVec.ofNat 64 A ∧ A + r.2 ≤ 0x5000000 := fun l hl h => by
    obtain ⟨B, e, -, h2⟩ := h
    have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem hl
    have h2 : B + r.2 ≤ idxAddr proveLabels l + 0x4000 := h2
    unfold idxAddr at h2
    exact ⟨B, e, by omega⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases fixed_inside (windows hF) prove_fits hr with ⟨l, hl, h⟩ | ⟨l, hl, rfl⟩
    · exact key l (fixed_labels hl) h
    · obtain ⟨e, -, h2⟩ := hF.slot l (List.mem_append_left _ hl)
      exact ⟨G l, e, Nat.le_trans h2 (by decide)⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact key s.1 (static_labels hs) (static_inside (windows hF) prove_fits hs)

/-- No object that the program only reads is at the first addresses. -/
theorem fixed_high (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) : 8 ≤ r.1.toNat := by
  have hn := hF.few
  rcases fixed_inside (windows hF) prove_fits hr with ⟨l, hl, B, e, h1, h2⟩ | ⟨l, hl, rfl⟩
  · have hx : proveLabels.idxOf l < proveLabels.length := List.idxOf_lt_length_of_mem (fixed_labels hl)
    have h1 : idxAddr proveLabels l ≤ B := h1
    have h2 : B + r.2 ≤ idxAddr proveLabels l + 0x4000 := h2
    unfold idxAddr at h1 h2
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_left _ hl)
    show 8 ≤ (gotAddr l).toNat
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A thread-local is in `[0x30000000, 0x300000A0)`. -/
theorem cell_at (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.cells tbP) :
    ∃ A, r.1 = BitVec.ofNat 64 A ∧ 0x30000000 ≤ A ∧ A + r.2 ≤ 0x300000A0 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  have h := (hF.cell c hc).2
  exact ⟨0x30000000 + C c.1, cell_addr hF hc, Nat.le_add_right _ _, by show 0x30000000 + C c.1 + c.2 ≤ _; omega⟩

theorem out_at {q : BitVec 64} (h : InRange (reg (mP G C) .rsi) 32 q) :
    0x28000300 ≤ q.toNat ∧ q.toNat < 0x28000320 := rgN (A := 0x28000300) (n := 32) h (by decide)

theorem stack_at {n : Nat} (hn : n ≤ 0x4000) {q : BitVec 64} (h : scratchRet (mP G C) n q) :
    0x3FFFC008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  have e : rspOf (mP G C) - BitVec.ofNat 64 n = BitVec.ofNat 64 (0x40000008 - n) := by
    show 0x40000008#64 - BitVec.ofNat 64 n = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  unfold scratchRet at h
  rw [e] at h
  have := rgN h (by omega)
  omega

/-- A byte below the heap, or in the thread's block, is off the run. -/
theorem off_run {q : BitVec 64} (h : q.toNat < 0x10000000 ∨ 0x30000000 ≤ q.toNat ∧ q.toNat < 0x31000000) :
    OffRun σ0 stackE 1 argR 0#64 0 (mP G C) q := by
  refine ⟨not_own (by omega), (fun _ hb => nomatch hb), ?_⟩
  rintro (hq | hq | hq | hq)
  · unfold argR at hq
    omega
  · have := out_at hq
    omega
  · exact no_buf hq
  · have := stack_at (Nat.le_refl _) hq
    omega

theorem held_apart (hF : HostFacts G C) :
    HeldApart proveImageAll σ0 tbP stackE 1 argR 0#64 0 (mP G C) where
  held r hr := by
    obtain ⟨A, e, h⟩ := region_at hF hr
    rw [e]
    refine ⟨dP_mapped (by omega), fun q hq => off_run ?_⟩
    have := rgN hq (by omega)
    omega
  cells r hr := by
    obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
    rw [e]
    refine ⟨dP_mapped (by omega), fun q hq => off_run ?_⟩
    have := rgN hq (by omega)
    omega
  cellsNoWrap r hr := by
    obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
    unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega
  cellsGot r hr := by
    obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
    intro l hl i hi hin
    obtain ⟨e', h3, h4⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, e', ← BitVec.ofNat_add] at hin
    have hb := rgN hin (by omega)
    rw [nat_ofNat (by omega)] at hb
    omega
  cellsOff r hr c hc q hq hq' := by
    obtain ⟨A, e, h⟩ := region_at hF hr
    obtain ⟨B, e', h3, h4⟩ := cell_at hF hc
    rw [e] at hq
    rw [e'] at hq'
    have := rgN hq (by omega)
    have := rgN hq' (by omega)
    omega
  cellsApart a ha b hb hab q hq hq' := by
    have h1 := (hF.cell a ha).2
    have h2 := (hF.cell b hb).2
    rw [cell_addr hF ha] at hq
    rw [cell_addr hF hb] at hq'
    have := rgN hq (by omega)
    have := rgN hq' (by omega)
    rcases hF.cells a ha b hb hab with h | h <;> omega

omit [Kraken.Labels] in
/-- `POOL`'s panics, std's lock and the other statics that `first_state` needs are among the labels with zeros. -/
theorem zero_mem : (globalPanicCountLabel ∈ zeroLabels ∧ envLockLabel ∈ zeroLabels ∧ minStackDlsymLabel ∈ zeroLabels) ∧
    spawnMinLabel ∈ zeroLabels ∧ hrkAvail ∈ zeroLabels ∧ hrkInsecure ∈ zeroLabels ∧ hrkDevice ∈ zeroLabels := by
  heavy_decide

theorem first_state (hF : HostFacts G C) : FirstState proveImageAll tbP (dP G C) where
  once := prove_onceAt (holds hF) hF.data
  panic := zero_at0 hF zero_mem.1.1 (n := 8) (by decide)
  std := by
    have h := cell_zero hF proveImageAll_statics.hooks locals_ne.2.2 (o := 0) (n := 8) (by decide)
    rw [show tbP + addrOf spawnHooksDtpoffLabel + BitVec.ofNat 64 0 = spawnHooksCell tbP from BitVec.add_zero _] at h
    exact ⟨zero_at0 hF zero_mem.1.2.1 (n := 4) (by decide),
      Or.inr (Or.inl (zero_at0 hF zero_mem.1.2.2 (n := 8) (by decide))), h,
      ⟨0, by decide, cell_zero hF proveImageAll_statics.hooks locals_ne.2.2 (o := 8) (n := 1) (by decide)⟩,
      Or.inl (zero_at0 hF zero_mem.2.1 (n := 8) (by decide))⟩
  random := ⟨⟨0, by decide, zero_at0 hF zero_mem.2.2.1 (n := 1) (by decide)⟩,
    ⟨0, by decide, zero_at0 hF zero_mem.2.2.2.1 (n := 1) (by decide)⟩,
    Or.inr (zero_at0 hF zero_mem.2.2.2.2 (n := 4) (by decide))⟩
  inTask := cell_zero0 hF proveImageAll_statics.inTask locals_ne.2.1
  worker := cell_zero0 hF proveImageAll_statics.worker locals_ne.1

/-- **Prove's loaded image** at the entry state. -/
theorem loaded (hF : HostFacts G C) :
    LoadedImage proveImageAll σ0 tbP (C scratchDtpoffLabel) stackE 1 argR 0#64 0 (mP G C) :=
  ⟨link_ok hF, prove_fileAt (holds hF) hF.data hF.near, loader_at hF, held_apart hF, first_state hF⟩

/-! ## The runtime and the process -/

theorem rtPre (hF : HostFacts G C) : RtPre (wrt 64) 64 σ0 (mP G C) := by
  obtain ⟨-, hi, -, -, -, -⟩ := EntryLoaded.rtPreE
  have hown : ∀ p, σ0.own p → 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 := fun p hp =>
    Classical.byContradiction fun h => not_own (by omega) hp
  have hat : ∀ l ∈ runtimeSyms, ∀ i < 8, (gotAddr l + BitVec.ofNat 64 i).toNat < 0x10000000 := fun l hl i hi => by
    obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)]
    omega
  refine ⟨stack_ok (by decide),
    (wrt 64).inv_frame _ _ _ hi fun p hp => ?_, ⟨(fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩,
    fun p hp ho => ?_, ⟨fun l hl => ⟨slot_word hF (List.mem_append_right _ hl), ?_, fun i hi ho => ?_⟩,
      (fun _ h => nomatch h), ?_⟩, fun l hl i hi hs => ?_⟩
  · have := hown p hp
    exact dP_far (by omega) (by omega)
  · have := hown p ho
    have := stack_at (by decide) hp
    omega
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega
  · have := hown _ ho
    have := hat l hl i hi
    omega
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) syms_nodup
    obtain ⟨e, h1, h2⟩ := hF.slot a (List.mem_append_right _ ha)
    obtain ⟨e', h3, h4⟩ := hF.slot b (List.mem_append_right _ hb)
    unfold Apart
    rw [e, e', nat_ofNat (by omega), nat_ofNat (by omega)]
    exact (hF.slots a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)).resolve_left hab
  · have := hat l hl i hi
    have := stack_at (by decide) hs
    omega

theorem process_start (hF : HostFacts G C) : ProcessStart σ0 tbP (C scratchDtpoffLabel) (dP G C) where
  scratch := by
    have hc : C scratchDtpoffLabel + 40 ≤ 160 := (hF.cell _ proveImageAll_statics.scratch).2
    have e : scratchCell tbP (C scratchDtpoffLabel) = BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) := by
      unfold scratchCell
      rw [← BitVec.ofNat_add]
    have z : ∀ o n, o + n ≤ 16 ∨ 24 ≤ o ∧ o + n ≤ 40 → ProverAsm.Runtime.WordAt (dP G C)
        (BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) + BitVec.ofNat 64 o) n 0 := fun o n h => by
      rw [← BitVec.ofNat_add]
      exact tls_zero (by omega) (by omega)
    have z0 := z 0 8 (by decide)
    rw [show BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) + BitVec.ofNat 64 0 =
      BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) from BitVec.add_zero _] at z0
    rw [e]
    refine ⟨z0, z 8 8 (by decide), ?_, ⟨0, z 24 8 (by decide), Nat.le_refl _⟩, ⟨0, z 32 1 (by decide), .inl rfl⟩,
      by decide, show (0x40#64).toNat + 64 * 0 ≤ 2 ^ 64 by decide, fun i hi => absurd hi (Nat.not_lt_zero _),
      dP_mapped (show 0x30000000 + C scratchDtpoffLabel + 40 ≤ 0x40001000 by omega), ?_⟩
    · show ProverAsm.Runtime.WordAt (dP G C) (BitVec.ofNat 64 (0x30000000 + C scratchDtpoffLabel) +
        BitVec.ofNat 64 16) 8 0x40
      refine wordAt_of_digits (by decide) fun i hi => ?_
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, dP_at (by omega)]
      refine congrArg some ?_
      unfold bytP
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases h0 : i = 0
      · subst h0
        exact (ite_eq_left rfl).trans (by decide)
      · have hd : ∀ i < 8, i ≠ 0 → (0 : UInt8) = UInt8.ofNat (0x40 / 256 ^ i) := by decide
        exact (ite_eq_right (by omega)).trans (hd i hi h0)
    · unfold NoWrap
      rw [nat_ofNat (by omega)]
      show 0x30000000 + C scratchDtpoffLabel + 40 ≤ 2 ^ 64
      omega
  main := show wtls 0 0 = BitVec.ofNat 64 tlsBase by decide
  workers i hi := by
    show wtls 0 i = 0
    rw [wtls, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

end

/-! ## The entry -/

section
variable [Host] {G C : Label → Nat}

/-- **All clauses at Prove's entry, together**: one memory and one state, for the whole image `proveImageAll`. -/
theorem entry_clauses (hF : HostFacts G C) (hf : RuntimeFits (wrt 64) 64) (hc : CContracts (wrt 64) 64 tbP) :
    EntryClauses proveImageAll (wrt 64) σ0 tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) 64 stackE 1
      wInput argR σ0.own 0#64 0 (mP G C) retE where
  input := ProverX64V3Clmul.Shim.InputAt.congr (d := dm) EntryLoaded.input_at fun p hp => by
    unfold argR at hp
    exact dP_far (by omega) (by omega)
  output := ProverX64V3Clmul.Shim.OutputAt.congr (d := dm) EntryLoaded.output_at (fun p hp => by
      rw [dm_get] at hp
      show ((dP G C).get? p).isSome = true
      rw [dP_get]
      split at hp
      · rename_i h
        rw [ite_eq_left h]
        rfl
      · cases hp) fun i hi => by
    have e := nat_add (A := 0x28000300) (i := i) (by omega)
    exact dP_far (p := BitVec.ofNat 64 0x28000300 + BitVec.ofNat 64 i) (by omega) (by omega)
  stack := stack_ok (Nat.le_refl _)
  align := show (0x40000008#64).toNat % 16 = 8 by decide
  df := rfl
  ret := fun i hi => by
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have e := nat_add (A := 0x40000008) (i := i) (by omega)
    exact (dP_far (p := BitVec.ofNat 64 0x40000008 + BitVec.ofNat 64 i) (by omega) (by omega)).trans
      (EntryLoaded.ret_at i hi)
  fits := hf
  cellEq := rfl
  contracts := hc
  pre := rtPre hF
  ownEq := rfl
  image := loaded hF
  start := process_start hF
  areas p hp := by
    unfold argR at hp
    refine ⟨fun h => ?_, no_buf, fun h => ?_, not_own (by omega)⟩
    · have := out_at h
      omega
    · have := stack_at (Nat.le_refl _) h
      omega
  outp p hp := by
    have hp := out_at hp
    refine ⟨no_buf, fun h => ?_, not_own (by omega)⟩
    have := stack_at (Nat.le_refl _) h
    omega
  buffer _ hp := absurd hp no_buf
  hole p hp := by
    have hp : 2 ^ 62 ≤ p.toNat := hp.1
    show ((dP G C).get? p).isNone = true
    rw [dP_get, ite_eq_right (by omega)]
    rfl

/-- **The statics are ready** at this entry: the case before the first use of the pool. -/
theorem entry_ready (hF : HostFacts G C) :
    ReadyState σ0 tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel)
      (OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel)) (dP G C) :=
  (loaded hF).ready proveImageAll_statics (process_start hF)

end

end

#guard_axioms EntryClauses.entryImagePre
#guard_axioms entry_clauses
#guard_axioms entry_ready

end ProverAsm.Witness.EntryProve

module

public import ProverAsm.Runtime.X64.LoadedStatics
public import ProverAsm.Runtime.X64.LoadedNames
import ProverAsm.Heavy

/-!
# What stays for the process at the first call

`ProcessAt` (`LoadedLayout.lean`) lists what no check on the read-only objects gives. At the first call most of it
follows from the file too.

- `BlockAt blk size top`: **where the calling thread's block of thread-locals is**: above the addresses below `top`,
  where the file is. A fact of the loader and the C library.
- `placesOk adr k size top I J`: a check on the layout: each object ends at most at `top`, and the thread-locals are in
  the block and pairwise apart.
- `indexOk`: the file has 16 bytes for each `tls_index`, the second word `0`.
- `ProcessLeft`: **what stays**: the functions that the loader bound, and that no object is the runtime's, the heap's or
  the call's.
- `processAt_first`: from these and `LoadedStatics.lean`, `ProcessAt`, `FirstState` and the empty `SCRATCH`.

**The `tls_index`es are the model's.** In an executable the linker has replaced each access by one instruction that
reads the thread pointer, and the file has no such object. A layout can put their labels at the address `0`: the ELF
header is there, mapped, with a second word `0`. Then the premises on them are facts of the file.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-- **The thread's block**, `size` bytes at `blk`, is above the addresses below `top` and does not reach `2 ^ 64`. -/
structure BlockAt (blk : BitVec 64) (size top : Nat) : Prop where
  above : top ≤ blk.toNat
  fits : blk.toNat + size < 2 ^ 64

section
variable (adr : Label → Option Nat) (k size top : Nat) (I J : Image)

/-- All objects of `I` and `J`, and the runtime's GOT slots, as regions. -/
def placedRg : List Rg := roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I ++ (roRg J ++ gotRg runtimeSyms)

/-- **The layout's places**: each object ends at most at `top`; the thread-locals are in the block and pairwise apart. -/
def placesOk : Bool :=
  decide (top < 2 ^ 64) &&
    ((placedRg I J).all fun r ↦ match adr r.1 with
      | some a => Nat.ble (a + r.2.1 + r.2.2) top
      | none => false) &&
    (I.locals.all fun s ↦ match tlsOff adr k s.1 with
      | some v => Nat.ble (v + s.2) size
      | none => false) &&
    I.locals.all fun s ↦ I.locals.all fun s' ↦ decide (s = s') ||
      match tlsOff adr k s.1, tlsOff adr k s'.1 with
      | some v, some v' => Nat.ble (v + s.2) v' || Nat.ble (v' + s'.2) v
      | _, _ => false

end

/-- **The file has 16 bytes for each `tls_index`**, which the program can not write, the second word `0`. -/
def indexOk (f : File) (adr : Label → Option Nat) (I : Image) : Bool :=
  I.tls.all fun l ↦ match adr l with
    | some a => (fileBytes f a 16).map List.length == some 16 && fileBytes f (a + 8) 8 == some (List.replicate 8 0)
    | none => false

/-- **The checks for the first call**, on the file `bs` and the layout: `firstOk`, `indexOk` and `placesOk` for Prove's
image. -/
def proverFirstOk (spec : X64ElfSpec) (lay : X64ElfLayout) (P : List (FlatSec Instr ConstExpr)) (bs : ByteArray)
    (k size top : Nat) : Bool :=
  placesOk (layoutAddr spec lay P) k size top proveImageAll execOnly &&
    match NativeRustc.Binary.Elf64.parse bs with
    | .ok f => tlsBlock f == some k && firstOk f (layoutAddr spec lay P) k proveImageAll &&
        indexOk f (layoutAddr spec lay P) proveImageAll
    | .error _ => false

/-- **The process at its first call**, for the file `bs`: `FirstLoaded` for Prove's statics and thread-locals. -/
def BytesFirst (spec : X64ElfSpec) (lay : X64ElfLayout) (P : List (FlatSec Instr ConstExpr)) (bs : ByteArray) (k : Nat)
    (blk : BitVec 64) (d : DataMem) : Prop :=
  ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → FirstLoaded f (staticsAt (layoutAddr spec lay P) proveImageAll)
    (cellsIn (layoutAddr spec lay P) k proveImageAll) blk d

/-- **What stays for the process** at the entry `m` of a first call, for the image `I` and the further objects `J`:

- `got`, `weak`: each GOT slot holds its function, a weak one its function or `0`;
- `cxa`: `__cxa_thread_atexit_impl` is linked;
- `offRun`: no byte of the image or of the thread-locals is the runtime's, in a live block, or the call's. -/
structure ProcessLeft [Kraken.Labels] (I J : Image) (σ : RtState) (tb : BitVec 64) (n unit : Nat)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  got : ∀ l ∈ I.got, SlotBound m l
  weak : ∀ l ∈ I.weak, WeakSlot m l
  cxa : CxaThreadAtexitLinked
  offRun : ∀ r ∈ I.fixed ++ I.writable ++ J.readOnly ++ I.cells tb, ∀ q, InRange r.1 r.2 q →
    OffRun σ n unit R buf cap m q

end

public section

/-- An address in a range that does not reach over `2 ^ 64`, as numbers. -/
theorem inRange_nat {a q : BitVec 64} {n : Nat} (hw : a.toNat + n ≤ 2 ^ 64) (h : InRange a n q) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have h : (2 ^ 64 - a.toNat + q.toNat) % 2 ^ 64 < n := h
  have := q.isLt
  have := a.isLt
  omega

section
variable [Kraken.Labels] {adr : Label → Option Nat} {k size top : Nat} {I J : Image} {blk tb : BitVec 64}

/-- A thread-local's address, as a number in the block. -/
theorem cell_nat (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (htb : tb = blk + BitVec.ofNat 64 k)
    (hB : BlockAt blk size top) {l : Label} {v n : Nat} (h : tlsOff adr k l = some v) (hn : v + n ≤ size) :
    (tb + addrOf l).toNat = blk.toNat + v := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hf := hB.fits
  have e : BitVec.ofNat 64 ((a + k) % 2 ^ 64) = BitVec.ofNat 64 a + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add]
    exact BitVec.eq_of_toNat_eq (by simp)
  rw [htb, addr_ofNat hadr ha, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k), ← e, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- **The thread-locals**, from the places: each is in the block, does not wrap around, and is off every object below
`top`; two are apart. -/
theorem cells_placed (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (htb : tb = blk + BitVec.ofNat 64 k)
    (hB : BlockAt blk size top) (h : placesOk adr k size top I J = true) :
    (∀ r ∈ I.cells tb, NoWrap r.1 r.2) ∧ (∀ r ∈ I.cells tb, GotApart r.1 r.2) ∧
      (∀ r ∈ I.fixed ++ I.writable ++ J.readOnly, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q) ∧
      ∀ a ∈ I.locals, ∀ b ∈ I.locals, a ≠ b →
        ∀ q, InRange (tb + addrOf a.1) a.2 q → ¬ InRange (tb + addrOf b.1) b.2 q := by
  simp only [placesOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨htop, hp⟩, hl⟩, hd⟩ := h
  have hf := hB.fits
  have ha := hB.above
  -- a cell as numbers
  have cell : ∀ s ∈ I.locals, ∃ v, tlsOff adr k s.1 = some v ∧ v + s.2 ≤ size ∧
      (tb + addrOf s.1).toNat = blk.toNat + v := fun s hs ↦ by
    have h := List.all_eq_true.mp hl s hs
    split at h
    · next v hv =>
      have hn := Nat.le_of_ble_eq_true h
      exact ⟨v, hv, hn, cell_nat hadr htb hB hv hn⟩
    · cases h
  have cellIn : ∀ s ∈ I.locals, ∀ q, InRange (tb + addrOf s.1) s.2 q → top ≤ q.toNat := fun s hs q hq ↦ by
    obtain ⟨v, -, hn, e⟩ := cell s hs
    have := inRange_nat (by omega) hq
    omega
  -- an object ends below `top`
  have place : ∀ g ∈ placedRg I J, ∀ q, InRange g.at.1 g.at.2 q → q.toNat < top := fun g hg q hq ↦ by
    have h := List.all_eq_true.mp hp g hg
    split at h
    · next a hga =>
      have hn := Nat.le_of_ble_eq_true h
      have e : g.lo = a + g.2.1 := by rw [Rg.lo, hadr _ _ hga]
      have := (inRange_lo (r := g) (by unfold Rg.Fits; omega) hq).2
      omega
    · cases h
  refine ⟨fun r hr ↦ ?_, fun r hr l hl i hi hin ↦ ?_, fun r hr c hc q hq hq' ↦ ?_, fun a hma b hmb hne q hq hq' ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, -, hn, e⟩ := cell s hs
    change (tb + addrOf s.1).toNat + s.2 ≤ 2 ^ 64
    omega
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have h1 := cellIn s hs _ hin
    have h2 := place (gotLabel l, 0, 8) (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, hl, rfl⟩))) (gotAddr l + BitVec.ofNat 64 i) (by
        rw [Rg.at_zero]
        change InRange (gotAddr l) 8 _
        unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        omega)
    omega
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    have h1 := cellIn s hs q hq'
    have h2 : q.toNat < top := by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨g, hg, rfl⟩ := fixed_at hr
          exact place g (List.mem_append_left _ (List.mem_append_left _ hg)) q hq
        · obtain ⟨g, hg, rfl⟩ := writable_at hr
          exact place g (List.mem_append_left _ (List.mem_append_right _ hg)) q hq
      · obtain ⟨g, hg, rfl⟩ := readOnly_at hr
        exact place g (List.mem_append_right _ (List.mem_append_left _ hg)) q hq
    omega
  · obtain ⟨v, hv, hn, e⟩ := cell a hma
    obtain ⟨v', hv', hn', e'⟩ := cell b hmb
    have h := List.all_eq_true.mp (List.all_eq_true.mp hd a hma) b hmb
    rw [hv, hv', decide_eq_false hne, Bool.false_or] at h
    have h1 := inRange_nat (by omega) hq
    have h2 := inRange_nat (by omega) hq'
    rcases Bool.or_eq_true_iff.mp h with h | h <;> have := Nat.le_of_ble_eq_true h <;> omega

end

/-- **The `tls_index`es**, from the file. -/
theorem index_of_file [Kraken.Labels] {f : File} {d : DataMem} {adr : Label → Option Nat} {I : Image}
    (hL : FileLoaded f d) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (h : indexOk f adr I = true) :
    ∀ l ∈ I.tls, Mapped d (addrOf l) 16 ∧ WordAt d (addrOf l + 8#64) 8 0 := by
  intro l hl
  have h := List.all_eq_true.mp h l hl
  split at h
  · next a ha =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨bs, hb, hn⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp h1)
    have m := mapped_of_bytes (bytesAt_of_file hL hb)
    have w := wordAt_bytes (bytesAt_of_file hL (beq_iff_eq.mp h2))
    rw [hn] at m
    rw [addr_ofNat hadr ha]
    rw [BitVec.ofNat_add] at w
    exact ⟨m, w⟩
  · cases h

/-! ## The first call -/

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {P lib : List (FlatSec Instr ConstExpr)} {bs : ByteArray}

/-- **`ProcessAt`, the statics' first values and the empty `SCRATCH`**, from the checks on the file, the thread's block,
the first bytes and what stays for the process. `hoff`: the layout's `@DTPOFF` of `SCRATCH`. -/
theorem processAt_first (hX : lay.structuralOkExt spec (P ++ lib) = true) {k size top off : Nat}
    (h : proverFirstOk spec lay P bs k size top = true) (hoff : layoutAddr spec lay P scratchDtpoffLabel = some off)
    {blk : BitVec 64} (hB : BlockAt blk size top) {σ : RtState} {n unit cap : Nat} {R : BitVec 64 → Prop}
    {buf : BitVec 64} {m : MachineData} (hld : BytesLoaded bs m.dmem) (hF : BytesFirst spec lay P bs k blk m.dmem) :
    letI : Host := mkX64HostExt spec lay (P ++ lib) hX
    ProcessLeft proveImageAll execOnly σ (blk + BitVec.ofNat 64 k) n unit R buf cap m →
      ProcessAt proveImageAll execOnly σ (blk + BitVec.ofNat 64 k) off n unit R buf cap m ∧
        FirstState proveImageAll (blk + BitVec.ofNat 64 k) m.dmem ∧
        ScratchAt m.dmem (scratchCell (blk + BitVec.ofNat 64 k) off) scratchEmpty := by
  let : Host := mkX64HostExt spec lay (P ++ lib) hX
  intro L
  have hadr := own_host hX
  obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · next f hf =>
    obtain ⟨h, hi⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
    have hL := hF f hf
    have hi := index_of_file (hld f hf) hadr hi
    obtain ⟨c1, c2, c3, c4⟩ := cells_placed hadr rfl hB hp
    have hsc : ScratchDtpoff off := (addr_ofNat hadr hoff).symm
    have hcell : (scratchDtpoffLabel, scratchCellBytes) ∈ proveImageAll.locals := by decide +kernel
    refine ⟨?_, firstState_of_file hL rfl hadr h, scratch_of_file hL rfl hadr h hsc ?_⟩
    · exact {
        loader := ⟨L.got, L.weak, fun l hl ↦ (hi l hl).2, hsc, L.cxa⟩
        words := fun r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
          exact (hi l hl).1) (writable_of_file hL hadr h r)
        offRun := fun r hr ↦ L.offRun r (List.mem_append_left _ hr)
        cells := fun r hr ↦ ⟨cells_of_file hL rfl hadr h r hr, L.offRun r (List.mem_append_right _ hr)⟩
        cellsNoWrap := c1
        cellsGot := c2
        cellsOff := c3
        cellsApart := c4 }
    · have := c1 _ (List.mem_map.mpr ⟨_, hcell, rfl⟩)
      unfold scratchCell
      rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from hsc]
      exact this
  · cases h

end

#guard_axioms cells_placed
#guard_axioms index_of_file
#guard_axioms processAt_first

end ProverAsm.Runtime.X64

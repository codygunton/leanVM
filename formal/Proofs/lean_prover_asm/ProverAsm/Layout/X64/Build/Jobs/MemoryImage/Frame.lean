module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.X64.Build.Jobs.WordsEff
public import ProverAsm.Layout.X64.Build.Jobs.Calls
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# The memory image's closure: a claim, its frame and its entry

A claim of the memory image's closure (`Ctx`): the machine at the entry `m0`, the job's environment, the memory and
`gpow`, the claim. `Ok` is what the claim's precondition (`ClaimPre`), the runtime's GOT slots (`GotSeen`) and the
counts' bound give at the entry. `Runs` is the step relation of the run: any that takes the instructions confined to the
claim's bytes, and the calls of `memcpy` within them.

The cut proof (`ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cuts`) runs with the outer memory `Out`: the
columns, which the claim writes through `memcpy` and the non-temporal stores, and the claim's stack
below the frame, which `memcpy` takes. Memory changes only on the claim's stack and in the columns
(`Mod`); the columns' bytes are the model's words of the cells done so far (`ColsAt`).

`entry_at`: the entry is at the entry cut (`entry`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.Witness.Columns (Memory Cell cellIn cellValues pageLog)

@[expose] public section

/-- The memory image's words: column `c`'s word `i` is the `F64` of cell `i`'s value `c`. -/
def memVal (mem : Memory) (gpow : Array LeanVM.Parameters.K) (c i : Nat) : BitVec 64 :=
  kWord ((cellValues gpow (mem.page (i >>> pageLog)) i).toArray.getD c 0)

/-- **A claim of the memory image's closure.** -/
structure Ctx where
  /-- The machine at the closure's entry. -/
  m0 : MachineData
  /-- The claim's stack, and the stack `memcpy` gets. -/
  S : Nat
  S' : Nat
  y : MemoryImageEnv
  mem : Memory
  gpow : Array LeanVM.Parameters.K
  cells : Nat
  cl : Claim

namespace Ctx

variable (x : Ctx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame's region (region `0`): the 488 bytes below the entry's RSP and its return address. -/
def fr : BitVec 64 := x.rsp0 - 480#64

/-- The job's bytes. -/
def J [Kraken.Labels] : BitVec 64 → Prop := MemoryImageJ x.y x.mem x.gpow x.cells

/-- The claim's stack below the frame's region: the stack `memcpy` takes. -/
def Below (p : BitVec 64) : Prop := InRange (x.rsp0 - BitVec.ofNat 64 x.S) (x.S - 480) p

/-- **The outer memory**: the columns and the claim's stack below the frame. -/
def Out (p : BitVec 64) : Prop := InColumns x.y.cols x.cells p ∨ x.Below p

/-- What the claim may change: its stack and the columns. -/
def Mod (p : BitVec 64) : Prop := scratch x.m0 x.S p ∨ InColumns x.y.cols x.cells p

/-- Column `k`'s address. -/
def col (k : Nat) : BitVec 64 := x.y.cols.getD k 0

/-- Byte `o` of column `k` in the image: byte `o % 8` of the model's word of cell `o / 8`. -/
def colByte (k o : Nat) : UInt8 := ProverAsm.Runtime.byteOf (memVal x.mem x.gpow k (o / 8)) (o % 8)

/-- **The columns so far**: byte `o` of column `k` is the image's from the claim's first cell to
`hi k`, the entry's elsewhere. -/
def ColsAt (hi : Nat → Nat) (d : DataMem) : Prop :=
  ∀ k < 4, ∀ o < 8 * x.cells, d.get? (x.col k + BitVec.ofNat 64 o) =
    if 8192 * x.cl.start ≤ o ∧ o < hi k then some (x.colByte k o)
    else x.m0.dmem.get? (x.col k + BitVec.ofNat 64 o)

end Ctx

section
variable [Kraken.Labels]

/-- **What the entry gives**: the claim's precondition, the job's invariant, `memcpy`'s GOT slot and the
counts' bound, as the cut proof uses them. -/
structure Ok (x : Ctx) : Prop where
  rdi : reg x.m0 .rdi = x.y.data
  rsi : (reg x.m0 .rsi).toNat = x.cl.start
  rdx : (reg x.m0 .rdx).toNat = x.cl.stop
  stack : StackOk x.m0 x.S
  offJ : ∀ p, scratchRet x.m0 x.S p → ¬ x.J p
  inv : MemoryImageInv x.y x.mem x.gpow x.cells x.m0.dmem
  df : x.m0.df = false
  gotW : WordAt x.m0.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8
  gotOff : ∀ p, InColumns x.y.cols x.cells p ∨ scratchRet x.m0 x.S p → GotApart p 1
  big : 480 ≤ x.S
  /-- A page's address is not null: the closure takes a null one for an absent page. -/
  pagesNe : ∀ p < x.mem.pages.size, x.y.pages p ≠ 0
  /-- The counts that the claims read are below `gpow`'s length, so no bound check fails. -/
  bound : ∀ i < x.cells, (cellIn (x.mem.page (i >>> pageLog)) i).count < x.gpow.size
  /-- The entry's calling rule: `memcpy` is called from the frame 480 bytes below. -/
  align : x.rsp0.toNat % 16 = 8

end

/-- **The run's steps `tr`**: they take each instruction that reads only `Rd` and writes only `Wr`, and a call of
`memcpy` whose accesses are within them; and the claim's stack, what the job's invariant states, `memcpy`'s GOT slot and
the claim's words are within them. -/
structure Runs [Host] (x : Ctx) (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) :
    Prop where
  lift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P
  memcpy : SpecR tr (Kraken.label! "memcpy")
    (fun m ↦ MemcpyPre m ∧ StackOk m x.S' ∧
      (CallRule m ∧ SameOutside x.m0.dmem m.dmem x.Mod ∧
        ∀ q, CopyMem x.S' m q → InColumns x.y.cols x.cells q ∨ scratchRet x.m0 x.S q) ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m x.S' q → Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m x.S' q → Wr q)
    (fun m m' ↦ UpToScratch x.S' MemcpyPost m m' ∧ m'.df = false)
  stack : ∀ q, scratchRet x.m0 x.S q → Rd q ∧ Wr q
  reads : ∀ q, InRegions (memoryImageReads x.y x.mem x.gpow) q → Rd q
  got : ∀ i < 8, Rd (gotAddr "memcpy" + BitVec.ofNat 64 i)
  words : ∀ q, wordsW x.y.cols 1024 x.cells x.cl q → Rd q ∧ Wr q

/-! ## Addresses -/

/-- **Bytes off a range are apart from its part**: `n` bytes from `a` none of which is among the `M` bytes
from `Y`, which hold the `L` bytes from `F`. -/
theorem apart_of_out {Y a F : BitVec 64} {M n L : Nat} (hY : Y.toNat + M ≤ 2 ^ 64)
    (ha : a.toNat + n ≤ 2 ^ 64) (hn : 0 < n) (hL : 0 < L) (hF1 : Y.toNat ≤ F.toNat) (hF2 : F.toNat + L ≤ Y.toNat + M)
    (h : ∀ i < n, ¬ InRange Y M (a + BitVec.ofNat 64 i)) :
    F.toNat + L ≤ a.toNat ∨ a.toNat + n ≤ F.toNat := by
  by_contra hc
  have hi : (if F.toNat ≤ a.toNat then 0 else F.toNat - a.toNat) < n := by split <;> omega
  refine h _ hi ((ProverX64V3Clmul.Runtime.inRange_iff hY).mpr ?_)
  rw [toNat_add_ofNat _ _ (by split <;> omega)]
  split <;> omega

/-- Byte `i` of the `32` bytes from `a`, among the four words at `a`, `a + 8`, `a + 16` and `a + 24`. -/
theorem mapped32 {d : DataMem} {a : BitVec 64} {v0 v1 v2 v3 : Nat} (h0 : WordAt d a 8 v0)
    (h1 : WordAt d (a + 8#64) 8 v1) (h2 : WordAt d (a + 16#64) 8 v2) (h3 : WordAt d (a + 24#64) 8 v3) :
    Mapped d a 32 := by
  intro i hi
  have e : ∀ o, o ≤ i → a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) :=
    fun o ho ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' ho]
  by_cases b0 : i < 8
  · exact h0.1 i b0
  by_cases b1 : i < 16
  · rw [e 8 (by omega)]; exact h1.1 _ (by omega)
  by_cases b2 : i < 24
  · rw [e 16 (by omega)]; exact h2.1 _ (by omega)
  · rw [e 24 (by omega)]; exact h3.1 _ (by omega)

/-- A byte `i < N` of a region `(a, N)` the closure reads is one of the job's bytes. -/
theorem j_of_read [Kraken.Labels] {y : MemoryImageEnv} {mem : Memory} {gpow : Array LeanVM.Parameters.K}
    {cells : Nat} {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ memoryImageReads y mem gpow) {i : Nat}
    (hi : i < N) : MemoryImageJ y mem gpow cells (a + BitVec.ofNat 64 i) :=
  ⟨(a, N), List.mem_append_right _ ha, by
    show ((a + BitVec.ofNat 64 i) - a).toNat < N
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.rsp (hx : Ok x) : x.S ≤ x.rsp0.toNat ∧ x.rsp0.toNat + 8 ≤ 2 ^ 64 :=
  ⟨hx.stack.1, hx.stack.2.1⟩

theorem Ok.fr_toNat (hx : Ok x) : x.fr.toNat = x.rsp0.toNat - 480 := by
  have := hx.rsp; have := hx.big
  simp only [Ctx.fr]
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem Ok.lo_toNat (hx : Ok x) : (x.rsp0 - BitVec.ofNat 64 x.S).toNat = x.rsp0.toNat - x.S := by
  have := hx.rsp
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := x.rsp0.isLt; omega

/-- A byte of the claim's stack, by its place. -/
theorem Ok.scratchRet_iff (hx : Ok x) {p : BitVec 64} :
    scratchRet x.m0 x.S p ↔ x.rsp0.toNat - x.S ≤ p.toNat ∧ p.toNat < x.rsp0.toNat + 8 := by
  have := hx.rsp
  have hl := hx.lo_toNat
  show InRange (x.rsp0 - _) _ p ↔ _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hl]; omega), hl]
  omega

theorem Ok.scratch_iff (hx : Ok x) {p : BitVec 64} :
    scratch x.m0 x.S p ↔ x.rsp0.toNat - x.S ≤ p.toNat ∧ p.toNat < x.rsp0.toNat := by
  have := hx.rsp
  have hl := hx.lo_toNat
  show InRange (x.rsp0 - _) _ p ↔ _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hl]; omega), hl]
  omega

theorem Ok.below_iff (hx : Ok x) {p : BitVec 64} :
    x.Below p ↔ x.rsp0.toNat - x.S ≤ p.toNat ∧ p.toNat < x.rsp0.toNat - 480 := by
  have := hx.rsp
  have := hx.big
  have hl := hx.lo_toNat
  show InRange (x.rsp0 - _) _ p ↔ _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hl]; omega), hl]
  omega

/-- The columns: mapped, not wrapping, pairwise apart and apart from what the closure reads. -/
theorem Ok.colsOut (hx : Ok x) :
    ColumnsOut x.m0.dmem x.y.cols x.cells (memoryImageReads x.y x.mem x.gpow) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hco⟩ := hx.inv
  exact hco

/-- A byte of the columns is a byte of the job's. -/
theorem Ok.j_of_cols {p : BitVec 64} (h : InColumns x.y.cols x.cells p) : x.J p := by
  obtain ⟨c, hc, hin⟩ := h
  exact ⟨(c, 8 * x.cells), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), hin⟩

/-- **A byte of the frame's region** is on the claim's stack, off the outer memory. -/
theorem Ok.frame (hx : Ok x) {i : Nat} (hi : i < 488) :
    (x.fr + BitVec.ofNat 64 i).toNat = x.fr.toNat + i ∧ scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) ∧
      ¬ x.Out (x.fr + BitVec.ofNat 64 i) ∧ (i < 480 → scratch x.m0 x.S (x.fr + BitVec.ofNat 64 i)) := by
  have := hx.rsp
  have := hx.big
  have hf := hx.fr_toNat
  have he : (x.fr + BitVec.ofNat 64 i).toNat = x.fr.toNat + i := toNat_add_ofNat _ _ (by omega)
  have hs : scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := hx.scratchRet_iff.mpr (by omega)
  refine ⟨he, hs, ?_, fun h4 ↦ hx.scratch_iff.mpr (by omega)⟩
  rintro (h | h)
  · exact hx.offJ _ hs (Ok.j_of_cols h)
  · rw [hx.below_iff] at h; omega

/-- **A byte of a region the closure reads**: one of the job's bytes, off the claim's stack, the
columns and the outer memory. -/
theorem Ok.read (hx : Ok x) {a : BitVec 64} {N : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow)
    {i : Nat} (hi : i < N) :
    x.J (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i) ∧
      ¬ x.Mod (a + BitVec.ofNat 64 i) ∧ ¬ x.Out (a + BitVec.ofNat 64 i) := by
  have hJ : x.J (a + BitVec.ofNat 64 i) := j_of_read ha hi
  have hs : ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i) := fun h ↦ hx.offJ _ h hJ
  have hc : ¬ InColumns x.y.cols x.cells (a + BitVec.ofNat 64 i) := fun ⟨c, hc, hin⟩ ↦
    hx.colsOut.2.2.1 _ ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hin⟩ ⟨(a, N), ha, by
      show ((a + BitVec.ofNat 64 i) - a).toNat < N
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩
  have hsc : ¬ scratch x.m0 x.S (a + BitVec.ofNat 64 i) := fun h ↦ hs (by
    rw [hx.scratch_iff] at h; exact hx.scratchRet_iff.mpr (by omega))
  refine ⟨hJ, hs, fun h ↦ h.elim hsc hc, fun h ↦ h.elim hc fun h ↦ hs ?_⟩
  rw [hx.below_iff] at h
  exact hx.scratchRet_iff.mpr (by omega)

/-- The regions the closure reads do not wrap around. -/
theorem Ok.readNoWrap (hx : Ok x) {a : BitVec 64} {N : Nat}
    (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow) : NoWrap a N :=
  hx.colsOut.2.2.2 _ ha

/-- **`memcpy`'s GOT slot**: it holds `memcpy`'s address, does not wrap, and is off the claim's
stack, the columns and the outer memory. -/
theorem Ok.got (hx : Ok x) :
    WordAt x.m0.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧
      NoWrap (gotAddr "memcpy") 8 ∧ ∀ i < 8,
      ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
      ¬ x.Mod (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧ ¬ x.Out (gotAddr "memcpy" + BitVec.ofNat 64 i) := by
  obtain ⟨hw, hnw⟩ := hx.gotW
  have off : ∀ i < 8, ∀ p, InColumns x.y.cols x.cells p ∨ scratchRet x.m0 x.S p → p ≠ gotAddr "memcpy" + BitVec.ofNat 64
      i :=
    fun i hi p hp he ↦ hx.gotOff p hp "memcpy" (by decide) i hi (by subst he; simp [InRange])
  refine ⟨hw, hnw, fun i hi ↦ ?_⟩
  have hs : ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
    fun h ↦ off i hi _ (.inr h) rfl
  have hc : ¬ InColumns x.y.cols x.cells (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
    fun h ↦ off i hi _ (.inl h) rfl
  refine ⟨hs, fun h ↦ h.elim (fun h ↦ hs ?_) hc, fun h ↦ h.elim hc fun h ↦ hs ?_⟩
  · rw [hx.scratch_iff] at h; exact hx.scratchRet_iff.mpr (by omega)
  · rw [hx.below_iff] at h; exact hx.scratchRet_iff.mpr (by omega)

/-- A byte the claim did not change since the entry. -/
theorem Ok.same_read (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod) {a : BitVec 64}
    {N : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow) {i : Nat} (hi : i < N) :
    d.get? (a + BitVec.ofNat 64 i) = x.m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  hs _ (hx.read ha hi).2.2.1

end

/-! ## The entry -/

theorem entry_rs : entry.rs = [(17, 488), (5, 32), (18, 8), (19, 32)] := rfl

theorem entry_ro : entry.ro = [1, 2, 3] := rfl

section
variable [Host] {k : Nat}

/-- The entry's ghosts. -/
abbrev gE (m : MachineData) : Nat → BitVec 64 :=
  entryG m 480 [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)]

theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 488) ∨ (r = 1 ∧ b = g 5 ∧ n = 32) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 32) := by
  have h' : (entry.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [entry_rs] at h'
  match r, h' with
  | 0, h' => simp at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | 3, h' => simp at h'; exact .inr (.inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | r + 4, h' => simp at h'

theorem gE_17 (m : MachineData) : gE m 17 = rspOf m - 480#64 := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem gE_5 (m : MachineData) : gE m 5 = reg m .rdi := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide)]; exact fixedG_reg m 480 .rdi

theorem gotAddr_memcpy : gotAddr "memcpy" = (Kraken.Labels.label! "memcpy@GOTPCREL").toBitVec := by
  simp [gotAddr, gotLabel]

theorem gE_18 (m : MachineData) : gE m 18 = gotAddr "memcpy" := by
  rw [gotAddr_memcpy]
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem gE_19 (m : MachineData) : gE m 19 = addrOf unwrittenCellLabel := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

/-- **A cut's regions within `Rd` and `Wr`**: each is the frame, or read-only and within `Rd`, or within both. -/
theorem Runs.cutIn {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {x : Ctx} (hx : Ok x)
    (hW : Runs x tr Rd Wr)
    {A : Cut2} {g : Nat → BitVec 64}
    (h : ∀ r b n, (A.regions g)[r]? = some (b, n) → (b = x.fr ∧ n = 488) ∨
    (r ∈ A.ro ∧ ∀ i < n, Rd (b + BitVec.ofNat 64 i)) ∨
      ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ Wr (b + BitVec.ofNat 64 i)) : A.In Rd Wr g := by
  intro r b n hr i hi
  rcases h r b n hr with ⟨rfl, rfl⟩ | ⟨hro, h⟩ | h
  · have := hW.stack _ (hx.frame hi).2.1
    exact ⟨this.1, fun _ ↦ this.2⟩
  · exact ⟨h i hi, fun hn ↦ absurd hro hn⟩
  · exact ⟨(h i hi).1, fun _ ↦ (h i hi).2⟩

/-- A part of a region that the closure reads is within `Rd`. -/
theorem Runs.sub {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {x : Ctx} (hx : Ok x)
    (hW : Runs x tr Rd Wr)
    {a : BitVec 64} {N o n : Nat} (ha : (a, N) ∈ memoryImageReads x.y x.mem x.gpow) (hn : o + n ≤ N) :
    ∀ i < n, Rd (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
  have := hx.readNoWrap ha
  unfold NoWrap at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hW.reads _ ⟨_, ha, inRange_ofNat (by omega) (by omega)⟩

/-- The entry's regions. -/
theorem Runs.entryIn {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {x : Ctx}
    (hx : Ok x) (hW : Runs x tr Rd Wr) :
    entry.In Rd Wr (gE x.m0) := by
  refine hW.cutIn hx fun r b n hr ↦ ?_
  have z : ∀ {a : BitVec 64} {N : Nat}, (a, N) ∈ memoryImageReads x.y x.mem x.gpow → ∀ i < N,
      Rd (a + BitVec.ofNat 64 i) := fun {a N} ha i hi ↦ by
    have := hW.sub hx (o := 0) (n := N) ha (by omega) i hi
    rwa [BitVec.add_zero] at this
  rcases entry_regions (k := k) (d := x.m0) (g := gE x.m0) hr with ⟨-, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨gE_17 _, rfl⟩
  · exact .inr (.inl ⟨by decide, by rw [gE_5, hx.rdi]; exact z (by simp [memoryImageReads])⟩)
  · exact .inr (.inl ⟨by decide, by rw [gE_18]; exact hW.got⟩)
  · exact .inr (.inl ⟨by decide, by rw [gE_19]; exact z (by simp [memoryImageReads])⟩)

/-- **The entry**: the claim's machine at the closure's address is at the entry cut, the outer memory
`Out`. -/
theorem entry_at (hp : Placed code k) {x : Ctx} (hx : Ok x)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (gE x.m0) x.m0) :
    At2 k x.m0 480 x.Out (fun _ _ ↦ False) entry P (gE x.m0) ⟨x.m0, Kraken.label! memoryImageTrampoline⟩ := by
  have hentry : Kraken.label! memoryImageTrampoline = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  obtain ⟨h0, h1, h2, h3, -, -, -, -, -, -, -, -, hunw, -⟩ := hx.inv
  have hF : (rspOf x.m0 - 480#64).toNat = x.fr.toNat := rfl
  have rData : (x.y.data, 32) ∈ memoryImageReads x.y x.mem x.gpow := by simp [memoryImageReads]
  have rUnw : (addrOf unwrittenCellLabel, 32) ∈ memoryImageReads x.y x.mem x.gpow := by
    simp [memoryImageReads]
  have hdnw := hx.readNoWrap rData
  have hunw' := hx.readNoWrap rUnw
  obtain ⟨hgot, hgnw, hgoff⟩ := hx.got
  have hfr := hx.fr_toNat
  have := hx.rsp
  have := hx.big
  have apartF : ∀ {a : BitVec 64} {N : Nat}, a.toNat + N ≤ 2 ^ 64 → 0 < N →
      (∀ i < N, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i)) →
      (rspOf x.m0 - 480#64).toNat + 488 ≤ a.toNat ∨ a.toNat + N ≤ (rspOf x.m0 - 480#64).toNat := by
    intro a N ha hn h
    refine apart_of_out (Y := x.rsp0 - BitVec.ofNat 64 x.S) (M := x.S + 8) (by rw [hx.lo_toNat]; omega) ha
      hn (by decide) (by rw [hF, hx.lo_toNat]; omega) (by rw [hF, hx.lo_toNat]; omega) h
  have hwf : (entry.envAt k (gE x.m0) x.m0).WFRo := by
    refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
    · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [gE_17, hF]; omega
      · rw [gE_5, hx.rdi]; exact hdnw
      · rw [gE_18]; exact hgnw
      · rw [gE_19]; exact hunw'
    · show (x.m0.dmem.get? _).isSome
      rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [gE_17]
        have := hx.stack.2.2 (x.S - 480 + i) (by omega)
        rwa [show rspOf x.m0 - BitVec.ofNat 64 x.S + BitVec.ofNat 64 (x.S - 480 + i) =
          rspOf x.m0 - 480#64 + BitVec.ofNat 64 i by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            have := (rspOf x.m0).isLt
            simp only [Ctx.rsp0] at *
            omega] at this
      · rw [gE_5, hx.rdi]; exact mapped32 h0 h1 h2 h3 i hi
      · rw [gE_18]; exact hgot.1 i hi
      · rw [gE_19]; rw [hunw i (by simpa using hi)]; rfl
    · have hro : (entry.envAt k (gE x.m0) x.m0).roRegions = [1, 2, 3] := rfl
      have hr0 : r = 0 := by
        rcases entry_regions h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rfl
        all_goals exact (hr (by rw [hro]; decide)).elim
      subst hr0
      rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨h0', -⟩
      · rw [gE_17]
        rcases entry_regions h' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · exact absurd rfl hne
        · rw [gE_5, hx.rdi]
          exact apartF hdnw (by decide) fun i hi ↦ (hx.read rData hi).2.1
        · rw [gE_18]
          exact apartF hgnw (by decide) fun i hi ↦ (hgoff i hi).1
        · rw [gE_19]
          exact apartF hunw' (by decide) fun i hi ↦ (hx.read rUnw hi).2.1
      all_goals cases h0'
  -- The label words: `memcpy`'s slot holds `memcpy`, `Cell::UNWRITTEN` zeros.
  have hlab : ∀ w ∈ labWords, ∀ i < w.n,
      x.m0.dmem.get? ((entry.envAt k (gE x.m0) x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (NativeRustcX64.Sym.byteOf (w.v.eval (entry.envAt k (gE x.m0) x.m0)) i) := by
    have b2 := entry_label_base (fsz := 480) (rest := [(5, 32)])
      (labs := [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)]) (lw := labWords) (ret := 0)
      (ro := [1, 2, 3]) (bd := []) (m0 := x.m0) (k := k) (j := 0) (by decide)
    have b3 := entry_label_base (fsz := 480) (rest := [(5, 32)])
      (labs := [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)]) (lw := labWords) (ret := 0)
      (ro := [1, 2, 3]) (bd := []) (m0 := x.m0) (k := k) (j := 1) (by decide)
    have hb2 : (entry.envAt k (gE x.m0) x.m0).base 2 = gotAddr "memcpy" := by rw [gotAddr_memcpy]; exact b2
    have hb3 : (entry.envAt k (gE x.m0) x.m0).base 3 = addrOf unwrittenCellLabel := b3
    intro w hw i hi
    simp only [labWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · change i < 8 at hi
      show x.m0.dmem.get? ((entry.envAt k (gE x.m0) x.m0).base 2 + BitVec.ofNat 64 (0 + i)) =
        some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! "memcpy").toBitVec i)
      rw [hb2, Nat.zero_add, hgot.byte hi, NativeRustcX64.Sym.byteOf, Nat.pow_mul]
    all_goals
      change i < 8 at hi
      change x.m0.dmem.get? ((entry.envAt k (gE x.m0) x.m0).base 3 + _) = _
      rw [hb3, hunw _ (by simp; omega), List.getElem_replicate]
      simp [Sym.eval, NativeRustcX64.Sym.byteOf]
  refine At2.entry2 hwf hlab (fun r b n hr i hi ↦ ?_) hP
  rcases entry_regions (k := k) (d := x.m0) (g := gE x.m0) hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩
  · rw [gE_17]; exact (hx.frame hi).2.2.1
  · rw [gE_5, hx.rdi]; exact (hx.read rData hi).2.2.2
  · rw [gE_18]; exact (hgoff i hi).2.2
  · rw [gE_19]; exact (hx.read rUnw hi).2.2.2

end

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage

module

public import ProverAsm.Contract.Prove.BuildArgsAt
public import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Heavy
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Contract.Prove.Hold

/-!
# The bytes that the build's arguments are read from

`argFoot` is the set of these bytes at a state: the caller's three structures, the program's instructions, the blocks
that the build frees, the trace's blocks, the layout's 208 bytes and the layout's blocks. `at_foot`: a memory that
agrees with the state's memory on them holds the same arguments. So a proof of `BuildPre` needs no premise on the set
`inputs` of the arguments that it is given: it takes the arguments with `argFoot` (`onFoot`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open NativeRustcX64.Sym (addr_add)

@[expose] public section

/-- The bytes that the arguments `a` are read from at the state `m`. -/
def argFoot (a : BuildArgs) (m : MachineData) (q : BitVec 64) : Prop :=
  InRegions (argRegions a m) q ∨ InRange (proveBuildLoc.layout m) 208 q ∨
    InRegions (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) q

/-- The arguments `a` with the bytes that they are read from at `m` as their inputs. -/
def onFoot (a : BuildArgs) (m : MachineData) : BuildArgs := { a with inputs := argFoot a m }

section
variable {d d' : DataMem}

theorem bytesAt_agree {a : BitVec 64} {n : Nat} {xs : List UInt8} (hx : BytesAt d a xs) (he : Agree d d' a n)
    (hn : xs.length ≤ n) : BytesAt d' a xs := fun i hi ↦ (he i (by omega)).trans (hx i hi)

/-- An instruction depends on its 48 bytes only. -/
theorem opAt_agree {a : BitVec 64} {op : ProverAsm.Model.Witness.Tables.Op} (h : OpAt d a op) (he : Agree d d' a 48) :
    OpAt d' a op := by
  obtain ⟨h1, h2, h3⟩ := h
  have b0 : ∀ {xs : List UInt8}, BytesAt d a xs → xs.length ≤ 48 → BytesAt d' a xs := fun hb hl ↦ bytesAt_agree hb he hl
  have b : ∀ {o : Nat} {xs : List UInt8}, BytesAt d (off a o) xs → o + xs.length ≤ 48 → BytesAt d' (off a o) xs :=
    fun hb hl ↦ bytesAt_agree hb (he.sub hl) (Nat.le_refl _)
  have w : ∀ {o v : Nat}, U32At d (off a o) v → o + 4 ≤ 48 → U32At d' (off a o) v := fun hw ho ↦
    Agree.wordAt hw (he.sub ho)
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h1 i hi, h2, ?_⟩
  cases op with
  | xor => exact ⟨b0 h3.1 (by simp), w h3.2.1 (by decide), w h3.2.2.1 (by decide), w h3.2.2.2 (by decide)⟩
  | mul => exact ⟨b0 h3.1 (by simp), w h3.2.1 (by decide), w h3.2.2.1 (by decide), w h3.2.2.2 (by decide)⟩
  | set o k =>
    exact ⟨b0 h3.1 (by simp), w h3.2.1 (by decide), b h3.2.2 (by rw [E_toBytes_length]; decide)⟩
  | deref => exact ⟨b0 h3.1 (by simp), w h3.2.1 (by decide), w h3.2.2.1 (by decide), w h3.2.2.2 (by decide)⟩
  | jump => exact ⟨b0 h3.1 (by simp), w h3.2.1 (by decide), w h3.2.2.1 (by decide), w h3.2.2.2 (by decide)⟩
  | keccak mm tail b8 cap out x flags =>
    obtain ⟨a1, ⟨a2, a3⟩, a4, a5, a6, a7, a8, a9⟩ := h3
    refine ⟨b0 a1 (by simp), ⟨b a2 (by simp), ?_⟩, fun j ↦ w (a4 j) (by have := j.isLt; omega), w a5 (by decide),
      w a6 (by decide), w a7 (by decide), w a8 (by decide), fun j ↦ w (a9 j) (by have := j.isLt; omega)⟩
    have hs : Agree d d' (off (off a 1) 5) 2 := (he.sub (o := 1) (k := 7) (by decide)).sub (by decide)
    cases hp : flags.place <;> rw [hp] at a3 <;> exact bytesAt_agree a3 hs (by simp)

/-- The capacity of a `Vec` whose first word is known. -/
theorem vecAt_cap {a p : BitVec 64} {n c : Nat} (h : VecAt d a p n) (hc : UsizeAt d a c) : n ≤ c := by
  obtain ⟨cap, h0, -, -, h3, -⟩ := h
  rw [← (wordOf_usizeAt h0).symm.trans (wordOf_usizeAt hc)]
  exact h3

/-- The memory image depends on its header and on the blocks that it owns. -/
theorem cellsAt_agree {a buf : BitVec 64} {mem : ProverAsm.Model.Witness.Columns.Memory} {pages : Nat → BitVec 64}
    (h : CellsAt d a mem pages buf) (he : Agree d d' a 32) (hb : Agree d d' buf (8 * mem.pages.size))
    (hp : ∀ p < mem.pages.size, Agree d d' (pages p) (32 * 2 ^ 16)) : CellsAt d' a mem pages buf := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, Agree.usizeAt h2 (he.sub (by decide)), vecAt_agree h3 fun i hi ↦ he i (by omega), h4, fun p hlt ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h5 p hlt
  refine ⟨a1, Agree.usizeAt a2 (hb.sub (by omega)), a3, a4, fun i hi ↦ ?_⟩
  have hc : Agree d d' (off (pages p) (32 * i)) 32 := (hp p hlt).sub (by omega)
  exact ⟨bytesAt_agree (a5 i hi).1 hc (by rw [E_toBytes_length]; decide),
    Agree.wordAt (a5 i hi).2 (hc.sub (by decide))⟩

end

variable {a : BuildArgs} {m : MachineData}

/-- **The arguments but the layout depend on `argRegions` only**: the execution, the program and the steps, not the
layout's 208 bytes and blocks. -/
theorem heap_foot (h : a.AtStart proveBuildLoc m m.dmem) (d : DataMem)
    (hd : ∀ q, InRegions (argRegions a m) q → d.get? q = m.dmem.get? q) :
    ExecAt d (proveBuildLoc.exec m) a ∧ ProgAt d (proveBuildLoc.program m) a.prog ∧
      (Mapped d (proveBuildLoc.blocks m) 24 ∧ UsizeAt d (off (proveBuildLoc.blocks m) 16) a.blocks.size ∧
        a.blocks.size ≤ 2 ^ 57 ∧ (a.LanesHeld → BlocksAt d (proveBuildLoc.blocks m) a.blocksBuf a.blocks)) ∧
      (a.LanesHeld → UsizeAt d (proveBuildLoc.blocks m) a.blocksCap) := by
  have reg : ∀ {r : BitVec 64 × Nat}, r ∈ argRegions a m → Agree m.dmem d r.1 r.2 := fun hr ↦
    Agree.of hd fun _ hi ↦ ⟨_, hr, inRange_offset hi⟩
  have ex : Agree m.dmem d (proveBuildLoc.exec m) 296 :=
    reg (r := (proveBuildLoc.exec m, 296)) (by simp [argRegions, buildReads])
  have bl : Agree m.dmem d (proveBuildLoc.blocks m) 24 :=
    reg (r := (proveBuildLoc.blocks m, 24)) (by simp [argRegions, buildReads])
  have pr : Agree m.dmem d (proveBuildLoc.program m) 24 :=
    reg (r := (proveBuildLoc.program m, 24)) (by simp [argRegions, buildReads])
  have tk : ∀ {r : BitVec 64 × Nat}, r ∈ a.taken → Agree m.dmem d r.1 r.2 := fun hr ↦
    reg (List.mem_append_right _ (List.mem_append_left _ hr))
  obtain ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8⟩, ⟨p, p1, p2⟩, ⟨b0, b1, b2, b3⟩, c, -⟩ := h
  refine ⟨⟨cellsAt_agree e1 (fun i hi ↦ ex i (by omega)) (fun i hi ↦ ?_) (fun p hp ↦ ?_),
      Agree.usizeAt e2 fun i hi ↦ ex i (by omega), Agree.usizeAt e3 (ex.sub (by decide)),
      Agree.usizeAt e4 (ex.sub (by decide)), Agree.usizeAt e5 (ex.sub (by decide)), (e6.congr fun q hq ↦ ?_).1,
      Agree.usizeAt e7 (ex.sub (by decide)), Agree.usizeAt e8 (ex.sub (by decide))⟩,
    ⟨p, vecAt_agree p1 pr, fun i hi ↦ opAt_agree (p2 i hi) ?_⟩,
    ⟨fun i hi ↦ by rw [bl i hi]; exact b0 i hi, Agree.usizeAt b1 (bl.sub (by decide)), b2, fun hL ↦
      ⟨vecAt_agree (b3 hL).1 bl, fun x hx s hs ↦ Agree.wordAt ((b3 hL).2 x hx s hs) ?_⟩⟩,
    fun hL ↦ Agree.usizeAt (c hL) fun i hi ↦ bl i (by omega)⟩
  · have hc := vecAt_cap e1.2.2.1 e2
    refine tk (r := (a.pagesBuf, 8 * a.pagesCap)) ?_ i (by dsimp only; omega)
    unfold BuildArgs.taken
    rw [ite_eq_right (by omega : ¬ a.pagesCap = 0)]
    simp
  · refine tk (r := (a.pages p, 32 * 2 ^ 16)) ?_
    unfold BuildArgs.taken
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)))
  · rcases hq with hq | ⟨r, hr, hq⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact ex.sub (o := 56) (k := 224) (by decide) i hi
    · exact hd q ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hq⟩
  · obtain ⟨_, -, q1, q2, -⟩ := p1
    have hb := reg (r := (BitVec.ofNat 64 (wordOf m.dmem (off (proveBuildLoc.program m) 8) 8),
      48 * wordOf m.dmem (off (proveBuildLoc.program m) 16) 8)) (by simp [argRegions, buildReads])
    rw [wordOf_usizeAt q1, wordOf_usizeAt q2, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    exact hb.sub (by dsimp only; omega)
  · have hc := vecAt_cap (b3 hL).1 (c hL)
    have hb : Agree m.dmem d a.blocksBuf (200 * a.blocksCap) := by
      refine tk (r := (a.blocksBuf, 200 * a.blocksCap)) ?_
      unfold BuildArgs.taken
      rw [ite_eq_right (by omega : ¬ a.blocksCap = 0)]
      simp
    exact hb.sub (by omega)

/-- **The arguments depend on `argFoot` only.** -/
theorem at_foot (h : a.AtStart proveBuildLoc m m.dmem) (d : DataMem)
    (hd : ∀ q, argFoot a m q → d.get? q = m.dmem.get? q) :
    a.AtStart proveBuildLoc m d :=
  let ⟨e, p, b, c⟩ := heap_foot h d fun q hq ↦ hd q (.inl hq)
  ⟨e, p, b, c, layoutAt_move h.2.2.2.2 (fun _ hi ↦ hd _ (.inr (.inl (inRange_offset hi)))) fun q hq ↦
    hd q (.inr (.inr hq))⟩

end

#guard_axioms heap_foot
#guard_axioms at_foot

end ProverAsm.Contract.Prove.EntryImage

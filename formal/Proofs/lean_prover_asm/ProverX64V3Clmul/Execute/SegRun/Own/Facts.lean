module

public import ProverX64V3Clmul.Execute.SegRun.Own.Call
public import ProverX64V3Clmul.Execute.SegRun.Own.Lanes
public import ProverX64V3Clmul.Runtime.Ghost.Cfg

/-!
# `Prediction::own` (x86-64): what each cut carries

The function as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts, `μ c j` the
measure each edge lowers. The heap part of every cut is `Heapish c`: the blocks the function
allocates are bytes the runtime owned or that were not data memory, so their writes need no dirty
range. Past the entry every cut has `Base`: the direction flag clear, ghost 22 the cursors' count
`n`, 23 and 24 the cursors' and the steps' pointers, 25 and 26 the prediction's words at `24` and
`88` (`fp`/`next_free`, `stride`/`dnf`).

- `Pa` after the first `malloc`: `A` (ghost 21) handed out, or a null pointer;
- `Pv`, `Po`: `A`'s vector loop at byte offset ghost 27, the scalar loop at entry ghost 31; the
  windows (`Win`) of the steps, the cursors and `A`;
- `Pb` after the second `malloc`: `B` (ghost 35), or a null pointer;
- `Pvb`, `Po'`: `B`'s loops at entry ghosts 36 and 37;
- `Pf` at the result: no cursors (`A`, `B` the dangling `8`), or both blocks live;
- `Pt` after `free(B)`: the result's words (ghosts 45, 46, `resVal`), `A` live.

`Goal ρ k c j g st`: from cut `j` the run `ρ` returns as `OwnPost` says, stops where it may (`RunCfg.Stp`), or reaches a cut of lower
measure.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

variable {A : Type}

/-- The `n` bytes from `b` lie in the block `q`. -/
def Within (b : BitVec 64) (n : Nat) (q : BitVec 64 × Nat) : Prop :=
  q.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ q.1.toNat + q.2

/-- `a - 2` as the code computes it. -/
def minus2 (x : BitVec 64) : BitVec 64 := 18446744073709551614#64 + x

/-- The result's low word (`resLo`): `fp` lanes of `a` and `b`. -/
def resLoV (c : Call A) (g : Nat → BitVec 64) : BitVec 64 :=
  pack (mxLow (lo32 (g 26) * lo32 (minus2 (reg c.m0 .rdx)) + lo32 (g 25)))
    (mxLow (lo32 (g 26) * lo32 (minus2 (reg c.m0 .rcx)) + lo32 (g 25)))

/-- The result's high word (`resHi`): the `next_free` lanes. -/
def resHiV (c : Call A) (g : Nat → BitVec 64) : BitVec 64 :=
  pack (mxLow (hi32 (g 26) * lo32 (minus2 (reg c.m0 .rdx)) + hi32 (g 25)))
    (mxLow (hi32 (g 26) * lo32 (minus2 (reg c.m0 .rcx)) + hi32 (g 25)))

/-- At the entry: the entry's state. -/
def Pe (c : Call A) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

variable [Kraken.Labels]

/-- The facts of every cut past the entry. -/
structure Base (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g22 : g 22 = BitVec.ofNat 64 c.nn
  g23 : g 23 = c.hc.ptr
  g24 : g 24 = c.hd.ptr
  g25 : g 25 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 24) 8)
  g26 : g 26 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 88) 8)

/-- The windows at ghosts `w`, `w + 1`, `w + 2`: the steps', the cursors' and the block `blk`'s
bytes from offset `o`. -/
def Win (c : Call A) (g : Nat → BitVec 64) (w : Nat) (blk o : BitVec 64) : Prop :=
  g w = c.hd.ptr + o ∧ g (w + 1) = c.hc.ptr + o ∧ g (w + 2) = blk + o

/-- After the first `malloc`. -/
structure Pa (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  pos : 0 < c.nn
  rt : ∃ σ', (g 21 = 0 ∧ RtNow c σ' [] d) ∨ (g 21 ≠ 0 ∧ RtNow c σ' [(g 21, c.blk)] d)

/-- `A`'s vector loop at byte offset `x` (ghost 27). -/
structure Pv (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  nn8 : 8 ≤ c.nn
  a0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, c.blk)] d
  x64 : (g 27).toNat % 64 = 0
  xlt : (g 27).toNat + 64 ≤ 64 * (c.nn / 8)
  win : Win c g 28 (g 21) (g 27)

/-- `A`'s scalar loop at entry `i` (ghost 31). -/
structure Po (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  a0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, c.blk)] d
  ilt : (g 31).toNat < c.nn
  win : Win c g 32 (g 21) (BitVec.ofNat 64 (8 * (g 31).toNat))

/-- After the second `malloc`. -/
structure Pb (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  pos : 0 < c.nn
  a0 : g 21 ≠ 0
  rt : ∃ σ', (g 35 = 0 ∧ RtNow c σ' [(g 21, c.blk)] d) ∨
    (g 35 ≠ 0 ∧ RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] d)

/-- `B`'s vector loop at entry `i` (ghost 36). -/
structure Pvb (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  nn8 : 8 ≤ c.nn
  a0 : g 21 ≠ 0
  b0 : g 35 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] d
  i8 : (g 36).toNat % 8 = 0
  ilt : (g 36).toNat + 8 ≤ 8 * (c.nn / 8)
  win : Win c g 38 (g 35) (BitVec.ofNat 64 (8 * (g 36).toNat))

/-- `B`'s scalar loop at entry `i` (ghost 37). -/
structure Pob (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  a0 : g 21 ≠ 0
  b0 : g 35 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] d
  ilt : (g 37).toNat < c.nn
  win : Win c g 41 (g 35) (BitVec.ofNat 64 (8 * (g 37).toNat))

/-- At the result. -/
structure Pf (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  rt : ∃ σ', (c.nn = 0 ∧ g 21 = 8#64 ∧ g 35 = 8#64 ∧ RtNow c σ' [] d) ∨
    (0 < c.nn ∧ g 21 ≠ 0 ∧ g 35 ≠ 0 ∧ RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] d)

/-- After `free(B)`. -/
structure Pt (c : Call A) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  pos : 0 < c.nn
  a0 : g 21 ≠ 0
  rt : ∃ σ', RtNow c σ' [(g 21, c.blk)] d
  lo : g 45 = resLoV c g
  hi : g 46 = resHiV c g

/-! ## The table of cuts -/

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => allocA
  | 2 => vecA
  | 3 => oneA
  | 4 => allocB
  | 5 => vecB
  | 6 => oneB
  | 7 => fin
  | _ => tail

/-- Each cut's facts. -/
def fact (c : Call A) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe c
  | 1 => Pa c
  | 2 => Pv c
  | 3 => Po c
  | 4 => Pb c
  | 5 => Pvb c
  | 6 => Pob c
  | 7 => Pf c
  | _ => Pt c

/-- Every cut's heap part: the bytes an allocator may hand out. -/
def heap (c : Call A) (_ : Nat) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop := Heapish c a

/-- A phase's weight. -/
abbrev ph (j : Nat) : Nat := (9 - j) * 2 ^ 66

/-- The measure: the phases in order, the entries left in a loop. -/
def μ (_ : Call A) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 2, g, _ => ph 2 + (2 ^ 64 - (g 27).toNat)
  | 3, g, _ => ph 3 + (2 ^ 64 - (g 31).toNat)
  | 5, g, _ => ph 5 + (2 ^ 64 - (g 36).toNat)
  | 6, g, _ => ph 6 + (2 ^ 64 - (g 37).toNat)
  | j, _, _ => ph j

/-- The return `OwnE` asks for, or a stop of the run `ρ`. -/
def Q (ρ : RunCfg) (c : Call A) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    OwnPost c.rt c.S c.σ c.p c.m0 st.data) ∨ ρ.Stp st

end

@[expose] public section

variable {A : Type} [Host]

/-- From cut `j` at `st`: the return, a stop, or a cut of lower measure. -/
def Goal (ρ : RunCfg) (k : Nat) (c : Call A) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually ρ.tr (fun st' ↦ Q ρ c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize (Out c) (heap c j') (node j') (fact c j') g' st' c.fr.rel ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

/-! ## The regions -/

public section

variable {A : Type}

theorem nn_le_cl (c : Call A) : c.nn ≤ c.p.at2.cursors.length := Nat.min_le_left _ _

theorem nn_le_dl (c : Call A) : c.nn ≤ c.p.dcur.length := Nat.min_le_right _ _

theorem bv_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by simp

section
variable [Kraken.Labels] {c : Call A} (he : Entry c)
include he

/-- A window of the steps is clean. -/
theorem dcur_win {o n : Nat} (h : o + n ≤ c.blk) (hn : 0 < n) :
    Clean c (c.hd.ptr + BitVec.ofNat 64 o) n :=
  (Entry.clean_of_area he.dcurArea).sub (by have := nn_le_dl c; simp only [Call.blk] at h; omega) hn

/-- A window of the cursors is clean. -/
theorem curs_win {o n : Nat} (h : o + n ≤ c.blk) (hn : 0 < n) :
    Clean c (c.hc.ptr + BitVec.ofNat 64 o) n :=
  (Entry.clean_of_area he.cursArea).sub (by have := nn_le_cl c; simp only [Call.blk] at h; omega) hn

/-- A window of the steps is apart from the frame and the result. -/
theorem dcur_apart {o n : Nat} (h : o + n ≤ c.blk) (hn : 0 < n) :
    Apart (c.hd.ptr + BitVec.ofNat 64 o) n c.base (frameSize + 8) ∧
      Apart (c.hd.ptr + BitVec.ofNat 64 o) n c.out 16 := by
  have hl := nn_le_dl c
  simp only [Call.blk] at h
  have hnw := he.dcurArea.2.1
  unfold NoWrap at hnw
  have ho : (c.hd.ptr + BitVec.ofNat 64 o).toNat = c.hd.ptr.toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  have h1 := he.area_frame he.dcurArea (by omega)
  have h2 := apart_of_bytes (by decide) (by omega) he.outDcur
  show _ ∧ Apart _ n (reg c.m0 .rdi) 16
  unfold Apart at h1 h2 ⊢
  refine ⟨?_, ?_⟩ <;> rw [ho] <;> omega

/-- A window of the cursors is apart from the frame and the result. -/
theorem curs_apart {o n : Nat} (h : o + n ≤ c.blk) (hn : 0 < n) :
    Apart (c.hc.ptr + BitVec.ofNat 64 o) n c.base (frameSize + 8) ∧
      Apart (c.hc.ptr + BitVec.ofNat 64 o) n c.out 16 := by
  have hl := nn_le_cl c
  simp only [Call.blk] at h
  have hnw := he.cursArea.2.1
  unfold NoWrap at hnw
  have ho : (c.hc.ptr + BitVec.ofNat 64 o).toNat = c.hc.ptr.toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  have h1 := he.area_frame he.cursArea (by omega)
  have h2 := apart_of_bytes (by decide) (by omega) he.outCurs
  show _ ∧ Apart _ n (reg c.m0 .rdi) 16
  unfold Apart at h1 h2 ⊢
  refine ⟨?_, ?_⟩ <;> rw [ho] <;> omega

end

variable [Kraken.Labels] {c : Call A}

/-- A function block's window: its bytes heapish, safe, mapped. -/
theorem RtNow.within {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {q : BitVec 64 × Nat} (hq : q ∈ bl) {b : BitVec 64} {n : Nat}
    (hw : Within b n q) :
    ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) ∧ ByteSafe σ' (b + BitVec.ofNat 64 i) ∧
      (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  have hH := hrt.handed q hq
  have hnw := hH.2.1
  unfold NoWrap at hnw
  obtain ⟨h1, h2⟩ := hw
  have heq : b + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 (b.toNat - q.1.toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [heq]
  exact ⟨hrt.heapish hq _ (by omega), hrt.safe hq (by omega), hH.1 _ (by omega)⟩

/-- A block's window is apart from a clean region. -/
theorem within_apart {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {q : BitVec 64 × Nat} (hq : q ∈ bl) {b : BitVec 64} {n : Nat}
    (hw : Within b n q) (hn : 0 < n) {b2 : BitVec 64} {n2 : Nat} (hc : Clean c b2 n2)
    (hn2 : 0 < n2) : Apart b n b2 n2 :=
  Fr.apart_of_heapish hn hn2 (fun i hi ↦ (hrt.within hq hw i hi).1) hc

omit [Kraken.Labels] in
/-- A window `[o, o + n)` of a block. -/
theorem within_of {q : BitVec 64 × Nat} (hnw : NoWrap q.1 q.2) {o n : Nat} (h : o + n ≤ q.2)
    (hn : 0 < n) :
    Within (q.1 + BitVec.ofNat 64 o) n q := by
  unfold NoWrap at hnw
  unfold Within
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Own

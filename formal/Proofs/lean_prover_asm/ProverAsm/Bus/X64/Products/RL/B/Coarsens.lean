module

public import ProverAsm.Bus.X64.Products.RL.B.Loops
public import ProverAsm.Bus.X64.Products.RL.B.LoopStep

/-!
# `RL`'s scalar message (part b): the `coarsen`s' windows

A `coarsen`'s cut's window (`WinIn`): a run of its source (`winIn_run`: the first loop's body `b1C`,
the second's `b2C`, the run before the end by the loops' facts, in the source's block by its fit), its
`malloc(64)` block (`winIn_mm`, `bkC`), the slot it pushes into (`winIn_st`, `stC`: the `Vec`'s
pointer plus `16 ·` its length, below its capacity).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN

@[expose] public section

/-! ### The blocks part b holds -/

/-- A `Vec` a cut holds: its block among the cut's. -/
theorem blk_mem {g : Nat → BitVec 64} {b : SBlk} {bs : List SBlk} (hb : b ∈ bs) {x : BitVec 64 × Nat}
    (hx : x ∈ blk g b) : x ∈ blks g bs :=
  List.mem_flatMap.mpr ⟨b, hb, hx⟩

theorem blk_vb {g : Nat → BitVec 64} {sz c p : Nat} : blk g (vb sz c p) = vblk sz (g c) (g p) := rfl

/-- A `Vec` on ghosts of nonzero capacity: its block. -/
theorem vblk_mem {sz : Nat} {c p : BitVec 64} (h : c ≠ 0) : (p, sz * c.toNat) ∈ vblk sz c p := by
  simp only [vblk, h, ↓reduceIte, List.mem_singleton]

theorem fitG_lc {g : Nat → BitVec 64} {l c : Nat} (h : FitG g (lc l c)) : (g l).toNat ≤ (g c).toNat := h

/-! ### The windows -/

section
variable {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g : Nat → BitVec 64}

/-- **A run's window in the source's block**: `C`'s window the run `i < L` of the source, its `Vec`
held, its length within its capacity. -/
theorem winIn_run {C : Cut2} {s : Src} {u : Nat} (hrs : C.rs[26]? = some (u, 16))
    (hown : ∀ b ∈ vblk 16 (g s.cp) (g s.pp), b ∈ σ.live ∧ bk b) (hfit : (g s.lp).toNat ≤ (g s.cp).toNat)
    (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2) (hpos : ∃ i < (g s.lp).toNat, At16 s g u i) : WinIn bk σ g C := by
  intro u' n' h
  rw [hrs] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
  obtain ⟨i, hi, hat⟩ := hpos
  have hc : g s.cp ≠ 0 := fun h0 => by rw [h0] at hfit; simp at hfit; omega
  obtain ⟨hlv, hbk⟩ := hown _ (vblk_mem hc)
  have hn := hnw _ hlv
  unfold NoWrap at hn
  have := run_win hn hfit hi
  unfold At16 at hat
  rw [hat]
  exact ⟨_, hlv, hbk, this.1, this.2⟩

/-- **The `malloc(64)` block's window**: the whole block. -/
theorem winIn_mm {C : Cut2} (hrs : C.rs[26]? = some (1115, 64))
    (hown : ∀ b ∈ vblk 16 (BitVec.ofNat 64 4) (g 1115), b ∈ σ.live ∧ bk b) : WinIn bk σ g C := by
  intro u' n' h
  rw [hrs] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
  obtain ⟨hlv, hbk⟩ := hown _ (vblk_mem (by decide))
  exact ⟨_, hlv, hbk, le_refl _, by simp⟩

/-- **The pushed slot's window**: the `Vec`'s pointer plus `16 ·` its length, below its capacity. -/
theorem winIn_st {C : Cut2} (hrs : C.rs[26]? = some (1125, 16))
    (hown : ∀ b ∈ vblk 16 (g 1122) (g 1120), b ∈ σ.live ∧ bk b) (hfit : (g 1121).toNat < (g 1122).toNat)
    (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2)
    (hsa : g 1125 = g 1120 + (g 1121 <<< 4)) : WinIn bk σ g C := by
  intro u' n' h
  rw [hrs] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
  have hc : g 1122 ≠ 0 := fun h0 => by rw [h0] at hfit; simp at hfit
  obtain ⟨hlv, hbk⟩ := hown _ (vblk_mem hc)
  have hn := hnw _ hlv
  unfold NoWrap at hn
  have hs : (g 1121 <<< 4).toNat = 16 * (g 1121).toNat := by
    rw [shl_toNat (by omega)]; omega
  have he : (g 1125).toNat = (g 1120).toNat + 16 * (g 1121).toNat := by
    rw [hsa, BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by dsimp only at hn; omega)]
  refine ⟨_, hlv, hbk, ?_, ?_⟩ <;> dsimp only at hn ⊢ <;> omega

end

/-! ### The runs before the end -/

theorem H1.win {s : Src} {g : Nat → BitVec 64} (h : H1 s g) (hne : g 1112 ≠ 0) :
    ∃ i < (g s.lp).toNat, At16 s g 1113 i := by
  obtain ⟨-, i, -, h13, h12⟩ := h
  exact ⟨i, lt_of_left_ne (h12 ▸ hne), h13⟩

theorem Pos.win {s : Src} {g : Nat → BitVec 64} (he : EF s g) (h : Pos s g 1119) (hne : g 1119 ≠ g 1114) :
    ∃ i < (g s.lp).toNat, At16 s g 1119 i := by
  obtain ⟨i, hi, h19⟩ := h
  exact ⟨i, lt_of_ne_end hi (by rw [← h19, ← he.1]; exact hne), h19⟩

/-! ### At the `coarsen`s' cuts -/

/-- The `coarsen`s' cuts. -/
def coC : List Nat := [6399, 6413, 6416, 6427, 6431, 6433, 6438, 6441, 6453, 6475, 6476, 6480, 6486, 6498, 6504, 6507, 6518, 6522, 6524, 6529, 6532, 6544, 6566, 6567, 6571, 6577, 6589]

section
variable {t : Nat} {g : Nat → BitVec 64}

theorem LI_6416 (h : LIc t 6416 g) : H1 (src1 t) g ∧ g 1112 ≠ 0 := h
theorem LI_6507 (h : LIc t 6507 g) : H1 src2 g ∧ g 1112 ≠ 0 := h
theorem LI_6441 (h : LIc t 6441 g) : EF (src1 t) g ∧ Pos (src1 t) g 1119 ∧ g 1119 ≠ g 1114 := h
theorem LI_6532 (h : LIc t 6532 g) : EF src2 g ∧ Pos src2 g 1119 ∧ g 1119 ≠ g 1114 := h

end

end

end ProverAsm.Bus.X64.Products.RL.B

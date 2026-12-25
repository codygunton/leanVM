module

public import ProverAsm.Ntt.X64.RebuildNext.Facts

/-!
# `next`, x86v3clmul: the facts from the call of `malloc` on

`RtAfter`: the runtime after `malloc` handed out the block. `Pa`: from `alloc` on, the run's
length `L` (ghost 32), the locals and the iterator's new words; `PAlloc` adds `malloc`'s outcome,
the block (30) or a null pointer. `Pc`: at a copy loop's head, `Pa`, the block, the mask (36), the
index `idx` (37) with the chunks' bases (38, 39), the words before `idx` masked into the block. The
heap part `Hb` is the block.

`regions_alloc`, `regions_copy`: a cut's regions as the ghosts give them. `dirty_alloc`: the bytes
the cuts from `alloc` on have written.
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext ProverAsm.Model.Ntt

@[expose] public section

/-- The runtime after `malloc` handed out the block `blk` of `8 L` bytes, at memory `d`. -/
structure RtAfter (c : Call) (σ' : RtState) (blk : BitVec 64) (L : Nat) (d : MachineData) : Prop where
  inv : c.rt.Inv σ' d.dmem
  la : LiveApart σ'
  own : ∀ p, σ'.own p → Heapish c p
  live : σ'.live = (blk, 8 * L) :: c.σ.live
  handed : Handed c.n c.σ σ' (fun _ => False) c.m0 d blk (8 * L)

/-- The block: the heap part of the cuts from `alloc` on. -/
def Hb (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 30) (8 * (g 32).toNat) a

/-- **From `alloc` on**: the run's length `L` (ghost 32), the run, the locals, the iterator's new
words, `&next` and `&rows`. -/
structure Pa (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  L1 : 1 ≤ (g 32).toNat
  Llen : (g 32).toNat ≤ c.len
  run : c.run = c.x.rest.take (g 32).toNat
  g19 : g 19 = c.x.ptr
  g22 : g 22 = c.x.np
  g23 : g 23 = c.x.rp
  g28 : g 28 = BitVec.ofNat 64 (c.x.rest.getD 0 0)
  g33 : g 33 = BitVec.ofNat 64 c.g
  g34 : g 34 = BitVec.ofNat 64 (c.next + (g 32).toNat)
  g35 : g 35 = BitVec.ofNat 64 c.next
  g42 : g 42 = off c.x.ptr (8 * (g 32).toNat)
  g43 : g 43 = BitVec.ofNat 64 (c.len - (g 32).toNat)

/-- At `alloc`: `Pa`, and `malloc` failed (RAX `0`) or handed out the block. -/
def PAlloc (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pa c g d ∧ (g 30 = 0 ∨ ∃ σ', RtAfter c σ' (g 30) (g 32).toNat d)

/-- **At a copy loop's head**: `Pa`, the block handed out, the mask (ghost 36), the index `idx` (37) at most `L`, the
chunks' bases (38, 39), the words before `idx` masked into the block. -/
structure Pc (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pa : Pa c g d
  rt : ∃ σ', RtAfter c σ' (g 30) (g 32).toNat d
  g36 : g 36 = BitVec.ofNat 64 (2 ^ c.g - 1)
  idx : (g 37).toNat ≤ (g 32).toNat
  g38 : g 38 = off c.x.ptr (8 * (g 37).toNat)
  g39 : g 39 = off (g 30) (8 * (g 37).toNat)
  done : ∀ j < (g 37).toNat, UsizeAt d.dmem (off (g 30) (8 * j)) (c.x.rest.getD j 0 % 2 ^ c.g)

/-! ## The regions -/

theorem regions_alloc [Host] {A : Cut2} (hrs : A.rs = allocRs) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) :
    (A.envAt k g d).regions = [(g 17, 88), (g 5, 48), (g 4, 48), (g 18, 8), (g 22, 8), (g 23, 8)] := by
  show A.regions g = _
  simp [Cut.regions, hrs, allocRs, baseRs]

theorem regions_copy [Host] {A : Cut2} {w : Nat}
    (hrs : A.rs = allocRs ++ [(38, w), (39, w)]) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    (A.envAt k g d).regions = [(g 17, 88), (g 5, 48), (g 4, 48), (g 18, 8), (g 22, 8), (g 23, 8),
      (g 38, w), (g 39, w)] := by
  show A.regions g = _
  simp [Cut.regions, hrs, allocRs, baseRs]

/-- The bytes of `allocDirty`: the frame's first 80, the iterator's slice words, `next`. -/
theorem dirty_alloc [Kraken.Labels] {env : Env} {b0 b2 b4 : BitVec 64}
    (h0 : env.regions[0]? = some (b0, 88)) (h2 : env.regions[2]? = some (b2, 48))
    (h4 : env.regions[4]? = some (b4, 8)) (hwf : env.WFRo) {a : BitVec 64}
    (h : InLim env allocDirty a) : InRange b0 80 a ∨ InRange b2 16 a ∨ InRange b4 8 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := h
  simp only [allocDirty, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have := hwf.noWrap 0 _ _ h0
    exact .inl ((inRange_iff (by omega)).mpr ⟨by simp only at h1; omega, by simp only at h2'; omega⟩)
  · rw [h2] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have := hwf.noWrap 2 _ _ h2
    exact .inr (.inl ((inRange_iff (by omega)).mpr ⟨by simp only at h1; omega, by simp only at h2'; omega⟩))
  · rw [h4] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have := hwf.noWrap 4 _ _ h4
    exact .inr (.inr ((inRange_iff (by omega)).mpr ⟨by simp only at h1; omega, by simp only at h2'; omega⟩))

end

end ProverAsm.Ntt.X64.RebuildNext

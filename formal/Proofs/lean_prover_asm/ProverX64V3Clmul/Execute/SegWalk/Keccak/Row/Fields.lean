module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Tbl
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: the row's fields

The push stores the row's 152 bytes at `2080(%rsp)` (staged at `528`), the fill, the pc, `fp` and the
bytecode count (`krowFlds`).

- `krow_src`: those fields, the 152 bytes as 19 words `fs8`, from the row's words at its entry;
- `rowNew_fields`: a row pushed with them has the model's fields (`kFields`): the placed fills, the
  counts, two to a word.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit

@[expose] public section

/-- The row's fields as the push writes them, the frame `d`: the 19 words at `2080`, then the
fill, the pc, `fp`, the bytecode count. -/
def fs8 (c : OpCtx) (d : DataMem) (fill : Nat) : List (Nat × Nat × Nat) :=
  (List.range 19).map (fun i ↦ (8 * i, 8, wordOf d (c.R + BitVec.ofNat 64 (2080 + 8 * i)) 8)) ++
    [(152, 8, fill), (160, 4, c.pc), (164, 4, c.fp), (168, 4, c.cnt)]

end

public section

/-- **The push's fields from the row's words** at the piece's entry. -/
theorem krow_src [Host] {r : DC} (P : r.Loc) (hTr : r.T = keccakT) {v : RowV}
    (hV : RowP r.c r.m.dmem v) (hpc : r.c.pc < 2 ^ 32) (hcn : r.c.cnt < 2 ^ 32)
    (wfp : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 124) 4 r.c.fp)
    (wn : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 816) 8 r.c.cnt) :
    r.Src (fs8 r.c r.m.dmem v.fill.toNat) := by
  intro k g d hg hF f hf
  have hoff : ∀ o n, offDirty keccakT o n = true → offDirty r.T o n = true := fun o n h ↦ by
    rw [hTr]; exact h
  have hfl : ∀ x ∈ krowFlds, x ∈ r.T.flds := fun x hx ↦ by rw [hTr]; exact hx
  have hfl2 : ∀ x ∈ krowFlds.drop 19, x ∈ r.T.flds := fun x hx ↦ hfl x (List.mem_of_mem_drop hx)
  obtain ⟨h0, -⟩ := RC.env_gh (k := k) (B := rowCut r.T) (more := [(29, 24), (35, r.T.rb)]) rfl hg
    (d := d)
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    have hi19 := List.mem_range.1 hi
    have w0 : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 (2080 + 8 * i)) 8
        (wordOf r.m.dmem (r.c.R + BitVec.ofNat 64 (2080 + 8 * i)) 8) :=
      ⟨fun t ht ↦ by
        rw [add_lit_ofNat]
        exact mapped_byte P.fr.mapped (RC.Loc.frame_byte P (by omega)).2, rfl⟩
    have w1 := hF.stg (528, 2080, 152) (by rw [hTr]; exact List.mem_singleton_self _) (8 * i) 8 _
      (by dsimp only; omega) w0
    have hv := Arith.Reads.load_of (Env.base_eq h0) (FrameAddress.frameW w1)
    dsimp only at hv
    rw [show 528 + 8 * i + 8 = 536 + 8 * i by omega] at hv
    exact ⟨.load 0 (536 + 8 * i) 8, hfl _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩)), hv,
      FrameAddress.wordAt_lt w0⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    have h32 : 2 ^ 32 = 256 ^ 4 := by norm_num
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨_, hfl2 (152, 8, .load 0 1800 8) (by simp [krowFlds]),
        DC.src8 (o := 1792) hg hF hV.fillW (by decide) (hoff _ _ (by decide)),
        FrameAddress.wordAt_lt hV.fillW⟩
    · exact ⟨_, hfl2 (160, 4, .un (.bytes 0 4) .W64 (.var 33)) (by simp [krowFlds]),
        DC.srcPc hg hpc, lt_of_lt_of_eq hpc h32⟩
    · exact ⟨_, hfl2 (164, 4, .load 0 132 4) (by simp [krowFlds]),
        DC.src8 (o := 124) hg hF wfp (by decide) (hoff _ _ (by decide)),
        FrameAddress.wordAt_lt wfp⟩
    · exact ⟨_, hfl2 (168, 4, .un .trunc .W32 (.load 0 824 8)) (by simp [krowFlds]),
        DC.src4 (o := 816) hg hF wn hcn (by decide) (hoff _ _ (by decide)),
        lt_of_lt_of_eq hcn h32⟩

/-- **A row pushed with the push's fields has the model's**, `v` the row's words in the frame `d`. -/
theorem rowNew_fields {c : OpCtx} {d d' : DataMem} {rs rs' : Nat → RowTable} {v : RowV}
    (hM : ∀ t < 152, (d.get? (c.R + BitVec.ofNat 64 (2080 + t))).isSome) (hV : RowP c d v)
    (h : RowNew d d' rs rs' 5 (fs8 c d v.fill.toNat)) :
    RowNew d d' rs rs' 5 (kFields c.pc c.fp c.cnt v) where
  old := h.old
  count := h.count
  new := by
    -- a word of the 152 bytes, in the row
    have hcp : ∀ o n x, o + n ≤ 152 → WordAt d (c.R + BitVec.ofNat 64 (2080 + o)) n x →
        WordAt d' (rowAt (rs' 5) 5 (rs 5).count + BitVec.ofNat 64 o) n x := by
      intro o n x ho hw
      refine wordAt_move hw fun i hi ↦ ?_
      obtain ⟨q, p, hp, e⟩ : ∃ q p, p < 8 ∧ o + i = 8 * q + p :=
        ⟨(o + i) / 8, (o + i) % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
      have w1 : WordAt d' (rowAt (rs' 5) 5 (rs 5).count + BitVec.ofNat 64 (8 * q)) 8
          (wordOf d (c.R + BitVec.ofNat 64 (2080 + 8 * q)) 8) :=
        (h.new _ (List.mem_append_left _
          (List.mem_map.2 ⟨q, List.mem_range.2 (by omega), rfl⟩))).2
      have w0 : WordAt d (c.R + BitVec.ofNat 64 (2080 + 8 * q)) 8
          (wordOf d (c.R + BitVec.ofNat 64 (2080 + 8 * q)) 8) :=
        ⟨fun t ht ↦ by
          rw [add_lit_ofNat, Nat.add_assoc]
          exact hM _ (by omega), rfl⟩
      have hx := FrameAddress.toNat_ofNat_lt
        (lt_of_lt_of_eq (FrameAddress.wordAt_lt w0) (by norm_num))
      rw [add_lit_ofNat, add_lit_ofNat, Nat.add_assoc, e, ← Nat.add_assoc,
        FrameAddress.known_of_wordAt w1 hx p hp, FrameAddress.known_of_wordAt w0 hx p hp]
    have hrb : rowBytes 5 = 176 := rfl
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
        have hi4 := List.mem_range.1 hi
        refine ⟨by dsimp only; omega, hcp (8 * i) 8 _ (by omega) ?_⟩
        rw [getElem!_pos v.pl i hi4]
        exact hV.placedW i hi4
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
        have hi30 := List.mem_range.1 hi
        refine ⟨by dsimp only; omega, hcp (32 + 4 * i) 4 _ (by omega) ?_⟩
        rw [show 2080 + (32 + 4 * i) = 2112 + 4 * i by omega]
        exact hV.cnts i hi30
    · exact h.new f (List.mem_append_right _ hf)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.PushMut
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: what the row keeps

- `not_fw`, `keep_word`: a frame word off the handler's writes `fw` (`fwOffs`), kept from the
  handler's entry to a piece's entry (`OpEnd`);
- `dirty_fw`: the row's end's dirty frame bytes are `fw`'s;
- `lanesStep_agree`: `keccak_steps`' step holds where memory agrees on its 24 bytes and its block;
- `rowBlocks_pos`, `block_pos`, `apart_handed`: the blocks' facts the end needs.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)

public section

/-- The handler's writes are frame bytes. -/
theorem fwOffs_ok : ∀ q ∈ fwOffs, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide

/-- The next pc, `pc + 1` at 32 bits. -/
theorem pc1_eval {pc : Nat} (h : pc + 1 < 2 ^ 32) :
    (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 pc))
      (BitVec.ofNat 64 1)).toNat % 2 ^ 32 = pc + 1 := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 pc) 0 4 = BitVec.ofNat 64 pc := by
    unfold Sym.bytesOf
    rw [FrameAddress.toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show pc < 2 ^ (8 * 4) by omega)]
  simp only [BinOp.apply, UnOp.apply, ext, Sym.low, Width.bits, hb, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A row block of any tables is not empty. -/
theorem rowBlocks_pos (rs : Nat → RowTable) {y : Region} (hy : y ∈ rowBlocks rs) : 0 < y.2 := by
  obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 hy
  unfold RowTable.blocks at hu
  rcases List.mem_append.1 hu with hu | hu
  · unfold VecHdr.block at hu
    split at hu
    · cases hu
    · next hc =>
      rw [List.mem_singleton.1 hu]
      have : (rs u).outer.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq h0)
      dsimp only; omega
  · obtain ⟨ch, -, hc⟩ := List.mem_flatMap.1 hu
    unfold VecHdr.block at hc
    split at hc
    · cases hc
    · next hc0 =>
      rw [List.mem_singleton.1 hc]
      have : ch.1.cap.toNat ≠ 0 := fun h0 ↦ hc0 (BitVec.eq_of_toNat_eq h0)
      have : 0 < rowBytes u := by unfold rowBytes; split <;> omega
      dsimp only
      exact Nat.mul_pos this (by omega)

/-- A block of a `Vec` of non-empty elements is not empty. -/
theorem block_pos {h : VecHdr} {sz : Nat} (hs : 0 < sz) {y : Region} (hy : y ∈ h.block sz) :
    0 < y.2 := by
  unfold VecHdr.block at hy
  split at hy
  · cases hy
  · next hc =>
    rw [List.mem_singleton.1 hy]
    have : h.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq h0)
    exact Nat.mul_pos hs (by omega)

/-- **A block apart from what a call handed out**: `x` not wrapping, mapped before the call, none of
it the runtime's nor `G`'s; `y` handed out of the runtime's memory, unmapped memory or `G`. -/
theorem apart_handed {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}
    {x y : Region} (hxnw : NoWrap x.1 x.2) (hxpos : 0 < x.2) (hxm : Mapped m.dmem x.1 x.2)
    (hxo : ∀ p, InRange x.1 x.2 p → ¬ σ.own p) (hxG : ∀ p, InRange x.1 x.2 p → ¬ G p)
    (hy : Handed S σ σ' G m m' y.1 y.2) (hypos : 0 < y.2) : Apart x.1 x.2 y.1 y.2 :=
  apart_of_bytes hxnw hy.2.1 hxpos hypos fun p hpx hpy ↦ by
    rcases (handed_byte hy hpy).1 with h | h | h
    · exact hxo p hpx h
    · exact not_isNone_of_isSome (mapped_byte hxm hpx) h
    · exact hxG p hpx h

/-- **`keccak_steps`' step where memory agrees** on its 24 bytes and its block. -/
theorem lanesStep_agree {d d1 d2 : DataMem} {la : BitVec 64} {hk hk' : VecHdr}
    {ks ks' : Array KeccakState} (hs : LanesStep d d1 la hk hk' ks ks')
    (hag : ∀ p, InRange la 24 p ∨ InRegions (hk'.block lanesBytes) p → d2.get? p = d1.get? p) :
    LanesStep d d2 la hk hk' ks ks' := by
  rcases hs with ⟨h1, h2, h3⟩ | ⟨lanes, h1, hv, hcap, hw, hb⟩
  · exact .inl ⟨h1, h2, fun p hp ↦ (hag p (by rw [h2]; exact hp)).trans (h3 p hp)⟩
  · have hlen := hv.2.2.2
    have hsz : ks'.size = ks.size + 1 := by rw [h1]; simp
    rw [hsz] at hlen
    have hcap0 : hk'.cap ≠ 0 := fun h0 ↦ by
      have : hk'.cap.toNat = 0 := by rw [h0]; rfl
      omega
    have hblk : (hk'.ptr, lanesBytes * hk'.cap.toNat) ∈ hk'.block lanesBytes := by
      simp only [VecHdr.block, hcap0, ↓reduceIte, List.mem_singleton]
    have inb : ∀ o < lanesBytes * hk'.cap.toNat,
        InRegions (hk'.block lanesBytes) (hk'.ptr + BitVec.ofNat 64 o) :=
      fun o ho ↦ ⟨_, hblk, inRange_off0 ho⟩
    have hL : lanesBytes = 200 := rfl
    refine .inr ⟨lanes, h1, ProverX64V3Clmul.Hints.VecHdrAt.of_agree hv fun p hp ↦ hag p (.inl hp),
      hcap, fun i hi ↦ (hw i hi).of_agree fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [add_lit_ofNat]
      exact hag _ (.inr (inb _ (by rw [hL]; omega)))
    · exact (hag _ (.inr (inb i (by rw [hL]; rw [hL] at hi; omega)))).trans (hb i hi)

end

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- **A frame byte off `fw`'s ranges** is not `fw`'s. -/
theorem not_fw (H : OpPre c) {j : Nat} (hj : j < 2800)
    (hout : ∀ q ∈ fwOffs, j < q.1 ∨ q.1 + q.2 ≤ j) : ¬ fw c (c.R + BitVec.ofNat 64 j) := by
  have HF := H.toHFrame
  obtain ⟨-, ej, -⟩ := Arith.frame_range HF (o := j) (k := 1) (by decide) (by omega)
  rintro (hr | ⟨q, hq, hin⟩)
  · have hT := H.on.rt.1.1
    rw [H.rsp] at hT
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega), ej] at hr
    omega
  · obtain ⟨hq0, hq1⟩ := fwOffs_ok q hq
    have := Arith.frame_in HF hq0 hq1 hin
    rw [ej] at this
    rcases hout q hq with h | h <;> omega

/-- **A frame word off `fw`'s ranges**, kept from the handler's entry to `m`. -/
theorem keep_word (H : OpPre c) {m : MachineData} (hE : OpEnd c (fw c) m) {o n v : Nat}
    (hon : o + n ≤ 2800) (hout : ∀ q ∈ fwOffs, o + n ≤ q.1 ∨ q.1 + q.2 ≤ o)
    (h : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by
    rw [add_lit_ofNat]
    have hself : InRange (c.R + BitVec.ofNat 64 (o + i)) 1 (c.R + BitVec.ofNat 64 (o + i)) := by
      have := inRange_off0 (b := c.R + BitVec.ofNat 64 (o + i)) (n := 1) (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact hE.keep _ ((Arith.frame_range H.toHFrame (o := o + i) (k := 1) (by decide)
      (by omega)).2.2 _ hself) (not_fw H (by omega) fun q hq ↦ by have := hout q hq; omega)

variable {r : DC}

/-- **A dirty frame byte at the row's end is `fw`'s.** -/
theorem dirty_fw (P : r.Loc) (H : OpPre r.c) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : MachineData} {p : BitVec 64} (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hp : InLim ((endCut keccakT).envAt k g d) (endCut keccakT).dirty p) : fw r.c p := by
  have HF := H.toHFrame
  obtain ⟨h0, h1, -, -, -⟩ := RC.env_gh (k := k) (B := endCut keccakT) (more := []) rfl hg (d := d)
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  have fwr : ∀ {o n : Nat}, (o, n) ∈ fwOffs → 0 < n → o + n ≤ 2800 →
      r.c.R.toNat + o ≤ p.toNat → p.toNat < r.c.R.toNat + o + n → fw r.c p :=
    fun hm hn hle h1' h2' ↦ .inr ⟨_, hm, by
      obtain ⟨hnw, he, -⟩ := Arith.frame_range HF hn hle
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]; exact ⟨h1', h2'⟩⟩
  have hd : (endCut keccakT).dirty =
      [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 200, 304), (1, 0, 272), (0, 536, 688),
        (0, 1432, 1464), (0, 1544, 1568)] := rfl
  rw [hd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hb hlo hhi
  all_goals try (rw [h0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; rw [e8] at hlo hhi)
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · exact fwr (o := 48) (n := 24) (by simp [fwOffs]) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 96) (n := 24) (by simp [fwOffs]) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 184) (n := 280) (by simp [fwOffs]) (by decide) (by decide) (by omega)
      (by omega)
  · rw [h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
    exact absurd ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
      (not_inRange_of_apart' P.fr.noWrap hnwS (P.fr.seg _ List.mem_cons_self) hf)
  · exact fwr (o := 528) (n := 240) (by simp [fwOffs]) (by decide) (by decide) (by omega)
      (by omega)
  · exact fwr (o := 1424) (n := 32) (by simp [fwOffs]) (by decide) (by decide) (by omega)
      (by omega)
  · exact fwr (o := 1496) (n := 240) (by simp [fwOffs]) (by decide) (by decide) (by omega)
      (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

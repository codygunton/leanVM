module

public import ProverAsm.Witness.X64.FromCommitted.Return
public import ProverAsm.Witness.X64.FromCommitted.Model
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
import ProverAsm.Heavy

/-!
# `from_committed`: its postcondition

`Back.post`: the return, seen from the entry (`Back`), with the result's words, is the contract's postcondition.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Semantics LeanVM.Parameters
open ProverAsm.Contract.KeccakGkr
open ProverAsm.Model.KeccakGkr.Witness (Extent fromCommitted)
open ProverX64V3Clmul.KeccakGkr.Prove (ExtentAt WitnessMAt blockWords)

public section

/-- A word in memory, as a layout's number in `R`. -/
theorem natAt_mk {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v)
    (hR : ∀ q, InRange a 8 q → R q) : NatAt R d a 8 v := by
  have hv : v < 256 ^ 8 := h.2 ▸ wordOf_lt_pow _ _ 8
  refine ⟨hv, (ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt h hv).2.1, fun i hi ↦ hR _ (Tramp.Run.inRange_add ?_)⟩
  simpa [leBytes] using hi

/-- **An extent in memory**: its three fields' words and its buffer's. -/
theorem extentAt_mk {R : BitVec 64 → Prop} {d : DataMem} {a p : BitVec 64} {e : Extent}
    (hw : ∀ q ∈ [(0, blockWords * e.blocks), (8, p.toNat), (16, blockWords * e.blocks), (24, e.first), (32, e.blocks)],
      WordAt d (a + BitVec.ofNat 64 q.1) 8 q.2) (hlt : blockWords * e.blocks < 2 ^ 63) (h0 : p ≠ 0) (h8 : p.toNat % 8 = 0)
    (hnw : p.toNat + 8 * (blockWords * e.blocks) ≤ 2 ^ 64)
    (hb : ∀ i < blockWords * e.blocks, WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 (e.words i).toNat)
    (hRa : ∀ q, InRange a 40 q → R q) (hRp : ∀ q, InRange p (8 * (blockWords * e.blocks)) q → R q) : ExtentAt R d a e := by
  have hin : ∀ {o : Nat}, o + 8 ≤ 40 → ∀ q, InRange (a + BitVec.ofNat 64 o) 8 q → R q := fun {o} ho q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
    refine hRa _ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Tramp.Run.inRange_add (by omega)
  have hin0 : ∀ q, InRange a 8 q → R q := fun q hq ↦ hRa q (by unfold InRange at *; omega)
  have w0 := hw (0, blockWords * e.blocks) (by simp)
  rw [show a + BitVec.ofNat 64 (0, blockWords * e.blocks).1 = a from BitVec.add_zero a] at w0
  have w16 : NatAt R d (at' a 16) 8 (blockWords * e.blocks) := natAt_mk (hw (16, blockWords * e.blocks) (by simp)) (hin (by decide))
  refine ⟨⟨blockWords * e.blocks, p.toNat, natAt_mk w0 hin0, natAt_mk (hw (8, p.toNat) (by simp)) (hin (by decide)), ?_, ?_, hlt,
    fun h ↦ h0 (BitVec.eq_of_toNat_eq h), h8, ?_, fun i hi ↦ ?_⟩, natAt_mk (hw (24, e.first) (by simp)) (hin (by decide)),
    natAt_mk (hw (32, e.blocks) (by simp)) (hin (by decide))⟩
  · rw [List.length_map, List.length_range]
    exact w16
  · rw [List.length_map, List.length_range]
  · rw [List.length_map, List.length_range]; exact hnw
  · rw [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_range, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine natAt_mk (hb i hi) fun q hq ↦ hRp q ?_
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Tramp.Run.inRange_add (by omega)

/-- Words from bytes that `wordByte` gives. -/
theorem word_of_bytes {d : DataMem} {p : BitVec 64} {n : Nat} {f : Nat → UInt64} (hn : 8 * n ≤ 2 ^ 64)
    (h : ∀ q, InRange p (8 * n) q → d.get? q = some (wordByte p f q)) {i : Nat} (hi : i < n) :
    WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 (f i).toNat := by
  refine Tramp.Run.wordAt_of_known (v := (f i).toBitVec) fun j hj ↦ ?_
  rw [h _ (Tramp.Run.inRange_add (by omega))]
  have e : (p + BitVec.ofNat 64 (8 * i + j) - p).toNat = 8 * i + j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold wordByte
  rw [e, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]
  exact congrArg some (Tramp.Run.byteOf_eq _ _).symm

/-- **A witness of one extent in memory**: the slot's words, the extent at `vp`, the padding. -/
theorem witness_mk {R : BitVec 64 → Prop} {d : DataMem} {a vp : BitVec 64} {W : ProverAsm.Model.KeccakGkr.Witness.WitnessM} {x : Extent}
    (hx : W.extents = [x]) (w0 : NatAt R d a 8 1) (w8 : NatAt R d (at' a 8) 8 vp.toNat) (w16 : NatAt R d (at' a 16) 8 1)
    (hv0 : vp ≠ 0) (hv8 : vp.toNat % 8 = 0) (hnw : vp.toNat + 40 ≤ 2 ^ 64) (hE : ExtentAt R d vp x)
    (hp : match W.padding with
      | none => NatAt R d (at' a 24) 8 vecNoneTag
      | some e => ExtentAt R d (at' a 24) e)
    (w64 : NatAt R d (at' a 64) 8 W.shape.nLog) (w72 : NatAt R d (at' a 72) 8 W.shape.depth) (w80 : NatAt R d (at' a 80) 8 W.written) :
    WitnessMAt R d a W := by
  refine ⟨?_, hp, w64, w72, w80⟩
  rw [hx]
  refine ⟨1, vp.toNat, w0, w8, w16, Nat.le_refl _, by decide, fun h ↦ hv0 (BitVec.eq_of_toNat_eq h), hv8, hnw, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by
    have hi : i < 1 := hi
    omega
  rw [show BitVec.ofNat 64 (vp.toNat + 40 * 0) = vp by rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  exact hE

/-- The model's extent. -/
@[expose] def Fn.extM (c : Fn) : Extent :=
  ⟨0, c.w, ((List.range c.w).foldl (fun m g ↦ ProverAsm.Model.KeccakGkr.Witness.fromCommittedChunk c.sh
    (ProverAsm.Model.KeccakGkr.Witness.colBuf c.col) (Extent.new 0 c.w fun _ ↦ 0) g m) ⟨fun _ ↦ 0, fun _ ↦ 0⟩).ext⟩

/-- The model's witness. -/
@[expose] def Fn.witM (c : Fn) : ProverAsm.Model.KeccakGkr.Witness.WitnessM :=
  fromCommitted c.sh c.inst (ProverAsm.Model.KeccakGkr.Witness.colBuf c.col) fun _ ↦ 0

theorem Fn.witM_extents (c : Fn) : c.witM.extents = [c.extM] := rfl

theorem Fn.witM_padding (c : Fn) : c.witM.padding = if c.w < 2 ^ c.sh.nLog / 512 then some ⟨c.w, 1, Tail.padWord c.sh.depth⟩ else none := by
  show (ProverAsm.Model.KeccakGkr.Witness.padding c.sh c.w fun _ ↦ 0).map (·.1) = _
  unfold ProverAsm.Model.KeccakGkr.Witness.padding
  by_cases hlt : c.w < 2 ^ c.sh.nLog / 512
  · rw [ite_eq_left (show c.w < c.sh.nBlocks from hlt), ite_eq_left hlt]
    simp only [Option.map_some, Extent.new, Extent.slot, Nat.sub_self, Nat.zero_mul, Nat.one_mul]
    rfl
  · rw [ite_eq_right (show ¬ c.w < c.sh.nBlocks from hlt), ite_eq_right hlt]
    rfl

variable [Kraken.Labels] {c : Fn} {σ3 : RtState} {l2 : Nat → BitVec 64 × Nat} {vp ext pad : BitVec 64} {e : MachineData}

/-- **The postcondition.** -/
theorem Back.post (B : Back c σ3 l2 vp ext pad e) (hc : c.Pre) (hdf : e.df = false)
    (hsv : ∀ r, calleeSaved r = true → e.regs.get64 r = c.m.regs.get64 r) (hv0 : vp ≠ 0) (hv8 : vp.toNat % 8 = 0)
    (hext : ext ≠ 0 ∧ ext.toNat % 8 = 0)
    (hw1 : ∀ q ∈ [(0, 1), (8, vp.toNat), (16, 1), (24, if c.w < 2 ^ c.sh.nLog / 512 then 320000 else 2 ^ 64 - 1), (32, pad.toNat),
        (40, 320000), (48, c.w), (56, 1), (64, c.sh.nLog), (72, c.sh.depth), (80, c.w)],
        WordAt e.dmem (reg c.m .rdi + BitVec.ofNat 64 q.1) 8 q.2)
    (hw2 : ∀ q ∈ [(0, 320000 * c.w), (8, ext.toNat), (16, 320000 * c.w), (24, 0), (32, c.w)],
        WordAt e.dmem (vp + BitVec.ofNat 64 q.1) 8 q.2)
    (hpad : c.w < 2 ^ c.sh.nLog / 512 → pad ≠ 0 ∧ pad.toNat % 8 = 0 ∧ Tail.PadDone c.sh.depth pad e.dmem) :
    FromCommittedPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.sh c.inst c.col c.m e := by
  show ∃ σ' lines' vp ext pad,
    DispatchPostAt c.rt c.S c.σ σ' c.pool c.wp c.cell c.T c.sc (resultBytes (reg c.m .rdi) vp ext pad c.w c.witM.padding.isSome) c.m.dmem lines'
      c.m e ∧ HoleKept c.m e ∧ NewLiveIn c.σ σ' c.T c.sc.lines lines' (resultBlocks vp ext pad c.w c.witM.padding.isSome) ∧
    WitnessMAt (resultBytes (reg c.m .rdi) vp ext pad c.w c.witM.padding.isSome) e.dmem (reg c.m .rdi) c.witM ∧
    FreshD c.S c.σ σ' c.T c.sc.lines c.m e vp 40 ∧ (0 < c.w → FreshD c.S c.σ σ' c.T c.sc.lines c.m e ext (2560000 * c.w)) ∧
    (c.witM.padding.isSome → FreshD c.S c.σ σ' c.T c.sc.lines c.m e pad 2560000)
  have hW : c.witM.padding.isSome = c.padded := by
    rw [c.witM_padding]
    unfold Fn.padded
    split
    · next h => exact (decide_eq_true h).symm
    · next h => exact (decide_eq_false h).symm
  rw [hW]
  obtain ⟨hKs, h25, hsz, hle, hitz, h9⟩ : KsAt c.m.dmem (reg c.m .r8) c.col.toList ∧ 25 * c.sh.n ≤ c.col.size ∧ 2560000 * c.w < 2 ^ 63 ∧
      c.inst ≤ c.sh.n ∧ WordAt c.m.dmem c.it 1 0 ∧ 9 ≤ c.sh.nLog := by
    obtain ⟨-, -, -, -, -, -, hv, -, hle, -, hk, h25, hsz, -, -, -, -, -, -, -, hitz, -⟩ := hc
    exact ⟨hk, h25, hsz, hle, hitz, hv.nLog_ge⟩
  have h512 : 512 * c.w ≤ c.sh.n := by
    have h2 : 2 ^ c.sh.nLog = 512 * 2 ^ (c.sh.nLog - 9) := by
      rw [show (512 : Nat) = 2 ^ 9 from rfl, ← Nat.pow_add]; congr 1; omega
    have hle : c.inst ≤ 2 ^ c.sh.nLog := hle
    show 512 * ((c.inst + 511) / 512) ≤ 2 ^ c.sh.nLog
    omega
  -- the result's bytes are the slot's and the blocks'
  have hres : ∀ b ∈ resultBlocks vp ext pad c.w c.padded, ∀ q, InRange b.1 b.2 q →
      resultBytes (reg c.m .rdi) vp ext pad c.w c.padded q := fun b hb q hq ↦ by
    unfold resultBlocks at hb
    simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · exact .inr (.inl hq)
    · split at hb
      · rw [List.mem_singleton.mp hb] at hq; exact .inr (.inr (.inl hq))
      · cases hb
    · split at hb
      · next hp => rw [List.mem_singleton.mp hb] at hq; exact .inr (.inr (.inr ⟨hp, hq⟩))
      · cases hb
  have mvp : (vp, 40) ∈ resultBlocks vp ext pad c.w c.padded := List.mem_cons_self
  have mext : 0 < c.w → (ext, 2560000 * c.w) ∈ resultBlocks vp ext pad c.w c.padded := fun hw ↦ by simp [resultBlocks, hw]
  have mpad : c.padded = true → (pad, 2560000) ∈ resultBlocks vp ext pad c.w c.padded := fun hp ↦ by simp [resultBlocks, hp]
  have hla := B.past.rt.1.2.1
  have nw : ∀ b ∈ resultBlocks vp ext pad c.w c.padded, b.1.toNat + b.2 ≤ 2 ^ 64 := fun b hb ↦ (hla.2.2 b (B.live b hb).1).2.1
  have hR88 : ∀ {o : Nat}, o + 8 ≤ 88 → ∀ q, InRange (reg c.m .rdi + BitVec.ofNat 64 o) 8 q →
      resultBytes (reg c.m .rdi) vp ext pad c.w c.padded q := fun {o} ho q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
    refine .inl ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Tramp.Run.inRange_add (by omega)
  have w88 : ∀ {o v : Nat}, (o, v) ∈ [(0, 1), (8, vp.toNat), (16, 1), (24, if c.w < 2 ^ c.sh.nLog / 512 then 320000 else 2 ^ 64 - 1),
      (32, pad.toNat), (40, 320000), (48, c.w), (56, 1), (64, c.sh.nLog), (72, c.sh.depth), (80, c.w)] → o + 8 ≤ 88 →
      NatAt (resultBytes (reg c.m .rdi) vp ext pad c.w c.padded) e.dmem (reg c.m .rdi + BitVec.ofNat 64 o) 8 v :=
    fun {o v} hm ho ↦ natAt_mk (hw1 (o, v) hm) (hR88 ho)
  have hr0 : reg c.m .rdi + BitVec.ofNat 64 0 = reg c.m .rdi := BitVec.add_zero _
  have w0 := w88 (o := 0) (v := 1) (by simp) (by decide)
  rw [hr0] at w0
  have hext' : ExtentAt (resultBytes (reg c.m .rdi) vp ext pad c.w c.padded) e.dmem vp
      c.extM := by
    refine extentAt_mk (p := ext) hw2 (by show 320000 * c.w < _; omega) hext.1 hext.2 ?_ (fun i hi ↦ ?_) (fun q hq ↦ .inr (.inl hq))
      fun q hq ↦ .inr (.inr (.inl ?_))
    · show ext.toNat + 8 * (320000 * c.w) ≤ 2 ^ 64
      rcases Nat.eq_zero_or_pos c.w with h0 | hw
      · rw [h0]; exact Nat.le_of_lt ext.isLt
      · have := nw _ (mext hw)
        simp only at this
        omega
    · have hi : i < 320000 * c.w := hi
      have hw : 0 < c.w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hi; omega
      have hb := word_of_bytes (n := 320000 * c.w) (by omega) (fun q hq ↦ B.vals q hw (by
        rwa [show 8 * (320000 * c.w) = 2560000 * c.w by omega] at hq)) hi
      have hm := extent_word (inst := c.inst) (sh := c.sh) hKs h512 h25 hi
      exact (congrArg (fun x : UInt64 ↦ WordAt e.dmem (ext + BitVec.ofNat 64 (8 * i)) 8 x.toNat) hm).mp hb
    · have hq : InRange ext (8 * (320000 * c.w)) q := hq
      rwa [show 8 * (320000 * c.w) = 2560000 * c.w by omega] at hq
  refine ⟨σ3, l2, vp, ext, pad, ?_, B.past.hole, ?_, ?_, B.past.freshD hc (B.live _ mvp).1 (B.live _ mvp).2, fun hw ↦ ?_, fun hp ↦ ?_⟩
  · refine ⟨B.past.rt, ⟨hsv, B.past.kept⟩, hdf, fun q hq ↦ ?_⟩
    by_cases hi : InRange c.it 1 q
    · obtain rfl := Tramp.inRange_one.mp hi
      have b1 := B.itZero.byte (i := 0) (by decide)
      have b2 := hitz.byte (i := 0) (by decide)
      rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at b1 b2
      rw [b1, b2]
    · refine B.past.same q fun hx ↦ hq ?_
      rcases hx with hx | hx | hx
      · refine Classical.or_iff_not_imp_right.mpr fun hn ↦ ⟨hx, fun ⟨b, hb, hb', hnl, hin⟩ ↦ hn ?_⟩
        rcases B.new b hb hb' with h | ⟨i, hi, h⟩
        · exact hres b h q hin
        · exact absurd h (hnl i hi)
      · exact absurd hx hi
      · exact .inr (.inl hx)
  · exact B.new
  · refine witness_mk c.witM_extents w0 (w88 (o := 8) (by simp) (by decide))
      (w88 (o := 16) (by simp) (by decide)) hv0 hv8 (nw _ mvp) hext' ?_ (w88 (o := 64) (v := c.sh.nLog) (by simp) (by decide)) (w88 (o := 72) (v := c.sh.depth) (by simp) (by decide))
      (w88 (o := 80) (v := c.w) (by simp) (by decide))
    rw [c.witM_padding]
    by_cases hlt : c.w < 2 ^ c.sh.nLog / 512
    · obtain ⟨p0, p8, pd⟩ := hpad hlt
      have hp : c.padded = true := decide_eq_true hlt
      rw [ite_eq_left hlt] at hw1 ⊢
      have wp : ∀ {o v : Nat}, (24 + o, v) ∈ [(0, 1), (8, vp.toNat), (16, 1), (24, 320000), (32, pad.toNat), (40, 320000), (48, c.w), (56, 1),
          (64, c.sh.nLog), (72, c.sh.depth), (80, c.w)] → WordAt e.dmem (reg c.m .rdi + BitVec.ofNat 64 24 + BitVec.ofNat 64 o) 8 v :=
        fun {o v} hm ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hw1 (24 + o, v) hm
      refine extentAt_mk (e := ⟨c.w, 1, Tail.padWord c.sh.depth⟩) (p := pad) (fun q hq ↦ ?_) (show 320000 * 1 < 2 ^ 63 by decide) p0 p8 (nw _ (mpad hp)) pd (fun q hq ↦ ?_)
        fun q hq ↦ .inr (.inr (.inr ⟨hp, hq⟩))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact wp (o := 0) (v := 320000) (by simp)
        · exact wp (o := 8) (by simp)
        · exact wp (o := 16) (v := 320000) (by simp)
        · exact wp (o := 24) (by simp)
        · exact wp (o := 32) (by simp)
      · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
        refine .inl ?_
        rw [show at' (NativeRustcX64.reg c.m .rdi) 24 = NativeRustcX64.reg c.m .rdi + BitVec.ofNat 64 24 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]
        exact Tramp.Run.inRange_add (by omega)
    · have := w88 (o := 24) (v := if c.w < 2 ^ c.sh.nLog / 512 then 320000 else 2 ^ 64 - 1) (by simp) (by decide)
      rw [ite_eq_right hlt] at this ⊢
      exact this
  · exact B.past.freshD hc (B.live _ (mext hw)).1 (B.live _ (mext hw)).2
  · exact B.past.freshD hc (B.live _ (mpad hp)).1 (B.live _ (mpad hp)).2

end

end ProverAsm.Witness.X64.FromCommitted

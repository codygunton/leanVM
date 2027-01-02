module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Phase
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.RunCongr
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Model
public import ProverAsm.Model.KeccakGkr.Clmul.SkipRun

/-!
# One `run_group` of the staging: the box's sums the model's (x86-64)

The machine at the prologue of group `half` of slice group `(r, zs)` (`At90`): the box's sums a
model's (`AccW`), the packs the slice group's staged packs (`PackW`), the row's weights on the
stack (`StkW`), the slot base, the group flag in RAX, the counters (`CtrAt`), memory kept as
`StageSpec` says. `group_step`: `run_group` takes it to `b124` (`At124`), the sums `run_group`'s on
the model (`runGroup_model`, `runGroup_acc_congr`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt WordAt.of_agree wordOf addrOf)
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- The box's sums `A` at the slots. -/
def AccW (d : DataMem) (box : BitVec 64) (A : ℕ → ℕ → Ymm) : Prop :=
  ∀ p < 130, ∀ k < 4, ∀ s : Fin 4, WordAt d (box + BitVec.ofNat 64 (128 * p + 32 * k + 8 * s)) 8 (A p k s).toNat

/-- The box's packs `P`. -/
def PackW (d : DataMem) (box : BitVec 64) (P : ℕ → ℕ → ℕ → BitVec 64) : Prop :=
  ∀ x < 5, ∀ q < 32, ∀ s < 4, WordAt d (box + BitVec.ofNat 64 (packOff x q s)) 8 (P x q s).toNat

/-- The row's weights `W` on the stack. -/
def StkW (d : DataMem) (F : BitVec 64) (W : ℕ → ℕ → Ymm) : Prop :=
  ∀ x < 5, ∀ k < 3, ∀ j : Fin 4, WordAt d (F + BitVec.ofNat 64 (wStackOff x k + 8 * j)) 8 (W x k j).toNat

/-- The loops' counters of slice group `(r, zs)`. -/
def CtrAt (d : DataMem) (F : BitVec 64) (r zs : Nat) : Prop :=
  WordAt d (F + 496#64) 8 (r + 1) ∧ WordAt d (F + 504#64) 8 (320 * r) ∧
    WordAt d (F + 512#64) 8 (4 * zs + 4) ∧ WordAt d (F + 520#64) 8 (15 - zs)

/-- The second pass's slot base of group `half`. -/
def slotBase (half : Nat) : Nat := (2 ^ 64 - 16 + 64 * half) % 2 ^ 64

/-- What the staging keeps of a machine state from the run's start `m0`. -/
def KeptFrom (F box : BitVec 64) (m0 m : MachineData) : Prop :=
  SKept F box m0.dmem m.dmem ∧ Kept m0.dmem m.dmem ∧ reg m .rbp = reg m0 .rbp ∧ m.df = false

/-- **At the prologue of group `half`** of slice group `(r, zs)`: the sums `A`, the slice group's
packs and weights. -/
structure At90 [Host] (k : Nat) (m0 : MachineData) (F box : BitVec 64) (weights : ℕ → Array (BitVec 64))
    (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64) (r zs half : Nat)
    (A : ℕ → ℕ → Ymm) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b90Offset)
  rsp : reg st.data .rsp = F
  r15 : reg st.data .r15 = box
  r14 : reg st.data .r14 = jtAddr 0
  r10 : reg st.data .r10 = BitVec.ofNat 64 half
  rax : (reg st.data .rax).toNat % 256 = if half = 0 then 1 else 0
  base : WordAt st.data.dmem (F + 8#64) 8 (slotBase half)
  ctr : CtrAt st.data.dmem F r zs
  acc : AccW st.data.dmem box A
  packs : PackW st.data.dmem box (staged embed block r zs)
  stk : StkW st.data.dmem F (wload weights r zs)
  kept : KeptFrom F box m0 st.data

/-- **At `b124`** after group `half` of slice group `(r, zs)`: the sums `A`. -/
structure At124 [Host] (k : Nat) (m0 : MachineData) (F box : BitVec 64) (weights : ℕ → Array (BitVec 64))
    (embed : (ℕ → BitVec 64) → ℕ → BitVec 32) (block : ℕ → BitVec 64) (r zs half : Nat)
    (A : ℕ → ℕ → Ymm) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b124Offset)
  rsp : reg st.data .rsp = F
  r15 : reg st.data .r15 = box
  base : WordAt st.data.dmem (F + 8#64) 8 (slotBase half)
  flag : st.data.dmem.get? (F + 28#64) = some (UInt8.ofNat (if half = 0 then 1 else 0))
  ctr : CtrAt st.data.dmem F r zs
  acc : AccW st.data.dmem box A
  packs : PackW st.data.dmem box (staged embed block r zs)
  stk : StkW st.data.dmem F (wload weights r zs)
  kept : KeptFrom F box m0 st.data

end

public section

theorem KeptFrom.trans {F box : BitVec 64} {m0 m1 m2 : MachineData} (h1 : KeptFrom F box m0 m1)
    (h2 : SKept F box m1.dmem m2.dmem) (h3 : Kept m1.dmem m2.dmem) (h4 : reg m2 .rbp = reg m1 .rbp)
    (h5 : m2.df = m1.df) : KeptFrom F box m0 m2 :=
  ⟨h1.1.trans h2, Kept.trans' h1.2.1 h3, h4.trans h1.2.2.1, h5.trans h1.2.2.2⟩

/-- A word read off memory where a word is. -/
theorem rd_of_wordAt {d : DataMem} {a : BitVec 64} {x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    rd d a = x := by
  rw [rd, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Bytes kept, words kept. -/
theorem wordAt_of_bytes {d d' : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v)
    (hb : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a 8 v :=
  WordAt.of_agree h hb


/-- The packs' words of a block in a `SkipBlock`'s words. -/
theorem word_packOff (sb : SkipBlock) {x q s : Nat} (hx : x < 5) (hq : q < 32) (hs : s < 4) :
    sb.word (packOff x q s) = sb.packs x q s := by
  unfold SkipBlock.word packOff
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  congr 1 <;> omega

/-- The sums' words in a `SkipBlock`'s words. -/
theorem word_acc (sb : SkipBlock) {p k : Nat} (hp : p < 130) (hk : k < 4) (s : Fin 4) :
    sb.word (128 * p + 32 * k + 8 * s) = sb.acc p k s := by
  unfold SkipBlock.word laneOf
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  have h1 : (128 * p + 32 * k + 8 * s) / 128 = p := by omega
  have h2 : (128 * p + 32 * k + 8 * s) / 32 % 4 = k := by omega
  have h3 : (⟨(128 * p + 32 * k + 8 * s) / 8 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = s :=
    Fin.ext (by simp only; omega)
  rw [h1, h2, h3]

section
variable [Host] {C : Conf} {k : Nat}

/-- **One `run_group`**: from the prologue of group `half` at the model's sums, `b124` at
`run_group`'s sums on the model. -/
theorem group_step (hp : Placed code k) {m0 : MachineData} {F box blk : BitVec 64}
    {wb : ℕ → BitVec 64} {sb : SkipBlock} {block : ℕ → BitVec 64}
    (hin : StageIn m0 F box blk wb sb block) {r zs half : Nat} (hh : half < 2)
    (htend : tendOk half = true) {Mdl : SkipBlock}
    (hpk : ∀ x < 5, ∀ q < 32, ∀ s < 4, Mdl.packs x q s = staged embedR block r zs x q s)
    (st : MachineState) (h : At90 k m0 F box sb.weights embedR block r zs half Mdl.acc st)
    (hC : ∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) :
    Eventually C.tr (At124 k m0 F box sb.weights embedR block r zs half
      (Mdl.runGroup half (wload sb.weights r zs)).acc) st := by
  set G := geoOf F box blk wb with hGdef
  have hG : GeoOk G st.data.dmem := geoOk_of hin h.kept.1 h.kept.2.1
  set V := Vlay st.data.dmem G (reg st.data .rax) with hV
  have hA : AtCut lay (T90 half) V st.data := atCut_T90 hG h.rsp h.r15 h.r14 h.r10 h.base
  refine (runGroup_model hp hh st hG.jtAt h.pc hA (lay_rgIn h.rsp h.r15 hC fun p h ↦ hCr p (.inr (.inr (.inr
    (h.elim (fun h ↦ ⟨0, by decide, h⟩) fun h ↦ ⟨1, by decide, h⟩)))))).monoR fun st' ⟨hpc', hA', hk', hw'⟩ ↦ ?_
  obtain ⟨hrsp', hr15'⟩ := lay_at_regs hk'.1
  have hF : reg st'.data .rsp = F := hrsp'.trans h.rsp
  have hbox : reg st'.data .r15 = box := hr15'.trans h.r15
  have hb0 : (lay.env st'.data V).base 0 = F := (lay_base0).trans hF
  -- The block at the prologue, read off: the model's sums, the slice group's packs and weights.
  have hacc : AccEq (blockV V).acc Mdl.acc := fun p hp kk hkk ↦ funext fun s ↦ by
    show V (boxVar (128 * p + 32 * kk + 8 * s)) = Mdl.acc p kk s
    rw [boxVar, show 788 + (128 * p + 32 * kk + 8 * s) / 8 = 788 + (16 * p + 4 * kk + s) by omega, hV,
      Vlay_box (by omega), show 8 * (16 * p + 4 * kk + s) = 128 * p + 32 * kk + 8 * s by omega]
    exact rd_of_wordAt (h.acc p hp kk hkk s)
  have hpks : ∀ x < 5, ∀ q < 16, ∀ s : Fin 4,
      (blockV V).packs x (16 * half + q) s = Mdl.packs x (16 * half + q) s := fun x hx q hq s ↦ by
    show V (boxVar (16640 + 1024 * x + 32 * (16 * half + q) + 8 * s)) = _
    rw [boxVar, show 788 + (16640 + 1024 * x + 32 * (16 * half + q) + 8 * s) / 8 =
      788 + packOff x (16 * half + q) s / 8 by unfold packOff; omega, hV, Vlay_box (by unfold packOff; omega),
      show 8 * (packOff x (16 * half + q) s / 8) = packOff x (16 * half + q) s by unfold packOff; omega]
    exact (rd_of_wordAt (h.packs x hx _ (by omega) s s.isLt)).trans (hpk x hx _ (by omega) s s.isLt).symm
  have hwv : ∀ x < 5, ∀ kk < 3, wV V x kk = wload sb.weights r zs x kk := fun x hx kk hkk ↦ funext fun j ↦ by
    have ho : wStackOff x kk % 8 = 0 ∧ wStackOff x kk + 32 ≤ 6304 :=
      (show ∀ x < 5, ∀ kk < 3, wStackOff x kk % 8 = 0 ∧ wStackOff x kk + 32 ≤ 6304 by decide) x hx kk hkk
    show V (stackVar (wStackOff x kk + 8 * j)) = _
    rw [stackVar, hV, Vlay_frame (by omega), show 8 * ((wStackOff x kk + 8 * j) / 8) = wStackOff x kk + 8 * j by omega]
    exact rd_of_wordAt (h.stk x hx kk hkk j)
  have hR : AccEq ((blockV V).runGroup half (wV V)).acc (Mdl.runGroup half (wload sb.weights r zs)).acc :=
    runGroup_acc_congr hh hacc hpks hwv
  -- The frame's words `run_group` keeps.
  have htend' := htend
  simp only [tendOk, Bool.and_eq_true, List.all_eq_true, List.elem_iff] at htend'
  obtain ⟨⟨h8, h24⟩, hvar⟩ := htend'
  have hkeep : ∀ o ∈ kwOffs ++ ctrOffs ++ stackOffs, ∀ i < 8,
      st'.data.dmem.get? (F + BitVec.ofNat 64 (o + i)) = st.data.dmem.get? (F + BitVec.ofNat 64 (o + i)) := by
    intro o ho i hi
    have hoo : o % 8 = 0 ∧ o + 8 ≤ 6304 :=
      (show ∀ o ∈ kwOffs ++ ctrOffs ++ stackOffs, o % 8 = 0 ∧ o + 8 ≤ 6304 by decide) o ho
    have := var_bytes hA' (hvar o ho) (d := st.data.dmem) (a := F + BitVec.ofNat 64 o)
      (by rw [hV, Vlay_frame (by omega), show 8 * (o / 8) = o by omega]; rfl) (Mapped.sub (hG.regs (F, 6304)
        (by simp [slayAt, hGdef, geoOf])).1 (by omega)) hi
    rwa [hb0, addr_add] at this
  refine ⟨hpc', hF, hbox, ?_, ?_, ?_, fun p hp kk hkk s ↦ ?_, fun x hx q hq s hs ↦ ?_, ?_, ?_⟩
  · -- The slot base.
    have hl : ∀ hf : Nat, hf < 2 → litW (64 * (hf : Int) - 16) = .lit (slotBase hf) := by decide
    rw [hl half hh] at h8
    have := lit_wordAt hA' h8 (by unfold slotBase; omega)
    rwa [hb0] at this
  · -- The group flag: RAX's low byte at the prologue.
    have hw := AtCut.word hA' h24 (i := 4) (by decide)
    rw [hb0, show (24 + 4 : Nat) = 28 from rfl] at hw
    rw [show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, hw]
    congr 1
    have hb := bchain_byte (env := lay.env st'.data V)
      ((List.range 4).map (fun t ↦ Sym.un (.bytes t 1) .W64 (.var 3)) ++
        (List.range 4).map fun t ↦ Sym.un (.bytes t 1) .W64 (.un .trunc .W32 (.var raxVar)))
      (fun x hx ↦ by
        simp only [List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;>
          simp only [Sym.eval, UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat] <;>
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num)))
      (by simp) 4 (by simp)
    rw [show flagWord = bchain _ from rfl, hb]
    simp only [List.getElem_append_right (by simp : (List.map _ (List.range 4)).length ≤ 4),
      List.length_map, List.length_range, Nat.sub_self, List.getElem_map, List.getElem_range]
    simp only [Sym.eval, UnOp.apply, Sym.bytesOf, byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [show (lay.env st'.data V).vars raxVar = reg st.data .rax from Vlay_rax (d := st.data.dmem) (G := G)]
    apply uint8_ofNat_eq
    have hr := h.rax
    simp only [ext, low, Width.bits, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    have h1 : (reg st.data .rax).toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ (8 * 1) % 2 ^ 64 % 256 =
        (reg st.data .rax).toNat % 256 := by omega
    rw [h1, hr]
    split <;> rfl
  · exact ⟨wordAt_of_bytes h.ctr.1 fun i hi ↦ by
      have := hkeep 496 (by decide) i hi; rwa [← addr_add] at this,
      wordAt_of_bytes h.ctr.2.1 fun i hi ↦ by have := hkeep 504 (by decide) i hi; rwa [← addr_add] at this,
      wordAt_of_bytes h.ctr.2.2.1 fun i hi ↦ by have := hkeep 512 (by decide) i hi; rwa [← addr_add] at this,
      wordAt_of_bytes h.ctr.2.2.2 fun i hi ↦ by have := hkeep 520 (by decide) i hi; rwa [← addr_add] at this⟩
  · -- The sums.
    have := hw' (16 * p + 4 * kk + s) (by omega)
    rw [hbox, show 8 * (16 * p + 4 * kk + s) = 128 * p + 32 * kk + 8 * s by omega, word_acc _ hp hkk,
      hR p hp kk hkk] at this
    exact this
  · -- The packs: `run_group` keeps them.
    have := hw' (packOff x q s / 8) (by unfold packOff; omega)
    rw [hbox, show 8 * (packOff x q s / 8) = packOff x q s by unfold packOff; omega, word_packOff _ hx hq hs] at this
    convert this using 2
    show staged embedR block r zs x q s = V (boxVar (16640 + 1024 * x + 32 * q + 8 * s))
    rw [boxVar, show 788 + (16640 + 1024 * x + 32 * q + 8 * s) / 8 = 788 + packOff x q s / 8 by unfold packOff; omega,
      hV, Vlay_box (by unfold packOff; omega), show 8 * (packOff x q s / 8) = packOff x q s by unfold packOff; omega]
    exact (rd_of_wordAt (h.packs x hx q hq s hs)).symm
  · -- The weights.
    intro x hx kk hkk j
    have ho : wStackOff x kk + 8 * j ∈ stackOffs := by
      simp only [stackOffs, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨x, hx, kk, hkk, j, j.isLt, rfl⟩
    exact wordAt_of_bytes (h.stk x hx kk hkk j) fun i hi ↦ by
      have := hkeep _ (List.mem_append_right _ ho) i hi; rwa [← addr_add] at this
  · exact h.kept.trans (skept_lay (G := G) hin.frN hin.frAl h.rsp h.r15 hA hA' hk' htend) hk'.2.2.2.1
      (hk'.2.2.2.2.2) hk'.2.2.2.2.1

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage

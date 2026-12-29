module

public import ProverX64V3Clmul.Execute.SegRun.Args.HeadStep
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `Prediction::args` (x86-64): the result

- `inLim_res`, `rtPost_of`: the function's writes as the runtime's return from the entry;
- `finish_step`: the table's 32 bytes to the result, the return (`ArgsPost`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Fr (heapish_not_clean)
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverX64V3Clmul.KeccakGkr (scratch_iff)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash predArgs)

public section

variable {c : Call}

section
variable [Kraken.Labels] (he : Entry c)
include he

/-- **The writes to the frame and the result**: on the function's stack, or the result. -/
theorem inLim_res {E : Env} (h0 : E.regions[0]? = some (c.base, frameSize + 8))
    (h1 : E.regions[1]? = some (c.out, 32)) {L : List (Nat × Nat × Nat)}
    (hL : ∀ q ∈ L, q = (0, 0, frameSize) ∨ q = (1, 0, 32)) {a : BitVec 64} (h : InLim E L a) :
    scratch c.m0 (c.S + argsFrame) a ∨ InRange c.out 32 a := by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
  rcases hL q hq with rfl | rfl
  · rw [h0] at hb
    cases hb
    refine .inl ((scratch_iff (by omega)).mpr ?_)
    simp only [frameSize] at r4 ha1 ha2 ⊢
    have : argsFrame = 224 := rfl
    omega
  · rw [h1] at hb
    cases hb
    have hnw := he.outNoWrap
    unfold NoWrap at hnw
    exact .inr ((inRange_iff hnw).mpr ⟨by simpa using ha1, by simpa using ha2⟩)

omit he in
/-- **The runtime's return from the entry**: to a state with the runtime at `σ'`, whose memory changed only in `R` (the
frame and the result), in heapish bytes, in outer memory or where the entry had no data memory. -/
theorem rtPost_of {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) (hk : SavedRel c.fr.rel c.m0 d) {R : BitVec 64 → Prop}
    (hR : ∀ a, R a → scratch c.m0 (c.S + argsFrame) a ∨ InRange c.out 32 a)
    (hs : SameOutside c.m0.dmem d.dmem (fun a => R a ∨ Heapish c a ∨ Out c a ∨ Unm c.m0 a)) :
    RtPost c.rt (c.S + argsFrame) c.σ σ' (InRange c.out 32) c.m0 d := by
  refine ⟨rtPost_saved hk fun _ h => h, hrt.at'.1, hrt.at'.2.1, fun p hp => hs p fun h => hp ?_, fun p hp => ?_,
    hrt.at'.2.2, hrt.threads⟩
  · rcases h with h | h | h | h
    · rcases hR p h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        change InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + argsFrame)) c.S p at h
        unfold scratch
        unfold InRange at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rcases hrt.own p hp with h | h
    · exact .inl h
    · exact .inr (.inl h)

end

theorem finish_lim : ∀ q ∈ finish.dirty ++ limF, q = (0, 0, frameSize) ∨ q = (1, 0, 32) := by decide

theorem exitOk_within {fsz : Nat} {A0 : Cut} {S : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A0 S a lim = true) : writesWithin S lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

variable [Host] {k : Nat}

/-- **The result**: the table's words copied, the return. -/
theorem finish_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c j) finish (Pe c) g st) : Goal k c j g st := by
  obtain ⟨hokX, hwr⟩ := ok_finish
  obtain ⟨hbase, t, σ', h35, h36, h37, hT, hrep, hend⟩ := hA.p
  refine At2.walkA hr hp hA (in_base he hr rfl rfl (BaseG.of (more := []) rfl rfl hA)) wFinish ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := finish.envAt k g st.data with hE
  have hm : Match E wFinish.S0 st'.data := hm
  have hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval E) := hpc
  have h0 : E.regions[0]? = some (c.base, frameSize + 8) := region0 (more := []) rfl hA
  have h1 : E.regions[1]? = some (c.out, 32) := region1 (more := []) rfl hA
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hokX
  have hW := exitOk_within hokX
  have hsafe : ∀ {bl : List (BitVec 64 × Nat)}, RtNow c σ' bl st.data → RtNow c σ' bl st'.data := fun hrt =>
    RtNow.leaf hA hrt hm hW fun q hq b n hb => by
      simp only [limF, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have h := hb
        rw [h0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨by simp [frameSize], writes_safe he (more := []) rfl hA hrt (.inl rfl) hb⟩
      · have h := hb
        rw [h1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨le_refl _, writes_safe he (more := []) rfl hA hrt (.inr (.inl rfl)) hb⟩
  -- a byte apart from the frame and the result is kept
  have hkeep : ∀ a, (∀ i < frameSize + 8, a ≠ c.base + BitVec.ofNat 64 i) → (∀ i < 32, a ≠ c.out + BitVec.ofNat 64 i) →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a hf ho =>
    hm.sameOutside_within hA.wf hW a fun ⟨q, hq, b, sz, hb, h2, h3⟩ => by
      have hn0 := he.frame_clean.1
      have hn1 := he.outNoWrap
      unfold NoWrap at hn0 hn1
      simp only [limF, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [h0] at hb
        cases hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (a := a) (n := frameSize + 8) (by omega)
          (by simp only at h3; omega)
        exact hf i hi rfl
      · rw [h1] at hb
        cases hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.out) (a := a) (n := 32) (by omega) (by simp only at h3; omega)
        exact ho i hi rfl
  -- the result's words
  have hword : ∀ q < 4, WordAt st'.data.dmem (c.out + BitVec.ofNat 64 (8 * q)) 8
      (([g 34, g 35, g 36, g 37].getD q 0).toNat) := fun q hq =>
    wordAt_of_digits (BitVec.isLt _) fun i hi => by
      rw [addr_add, hm.mem 1 _ 32 h1 _ (by omega), memByte, hwr _ (by omega), show (8 * q + i) / 8 = q by omega,
        show (8 * q + i) % 8 = i by omega]
      simp only [Sym.byteOf]
      rw [Nat.pow_mul]
      interval_cases q <;> rfl
  have hw0 := hword 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at hw0
  have small : ∀ {x : Nat} {y : BitVec 64}, y = BitVec.ofNat 64 x → x < 2 ^ 64 → y.toNat = x := fun h hx => by
    rw [h]; exact ofNat_toNat_lt hx
  have seeds : seedsUpTo c.p c.kk c.nArgs = seedMap (predArgs c.p c.kk) := by
    unfold seedsUpTo
    rw [List.take_of_length_le (by rw [predArgs_length])]
  -- the postcondition, from the table's body at the return
  have fin : ∀ {bl : List (BitVec 64 × Nat)}, RtNow c σ' bl st'.data → TblAt st'.data.dmem (g 34) t →
      t.mask < 2 ^ 64 → t.growth < 2 ^ 64 → t.items < 2 ^ 64 →
      ((t.mask = 0 ∧ t.items = 0 ∧ g 34 = addrOf emptyGroupLabel ∧ σ'.live.Perm c.σ.live) ∨
        (3 ≤ t.mask ∧ σ'.live.Perm (cellTableBlock (g 34) t.mask :: c.σ.live) ∧
          Handed (c.S + argsFrame) c.σ σ' (fun _ ↦ False) c.m0 st'.data (cellTableBlock (g 34) t.mask).1
            (cellTableBlock (g 34) t.mask).2)) → ArgsPost c.rt c.S c.σ c.p c.m0 st'.data :=
    fun hrt hT' m1 m2 m3 hb => by
      refine ⟨σ', g 34, t, rtPost_of hrt e3 (fun a h => inLim_res he h0 h1 finish_lim h) e4, hm.df.trans hbase.df, hrt.hole,
        fun a ha => hrt.own a ha,
        ⟨⟨hw0, ?_, ?_, ?_, hT'.align, hT'.ctrlBytes, hT'.elems⟩, by rw [← seeds]; exact hrep⟩, hb⟩
      · have h := hword 1 (by decide)
        rwa [show ([g 34, g 35, g 36, g 37].getD 1 0).toNat = t.mask from small h35 m1] at h
      · have h := hword 2 (by decide)
        rwa [show ([g 34, g 35, g 36, g 37].getD 2 0).toNat = t.growth from small h36 m2] at h
      · have h := hword 3 (by decide)
        rwa [show ([g 34, g 35, g 36, g 37].getD 3 0).toNat = t.items from small h37 m3] at h
  refine .done _ (.inl (.inl ⟨e1, e2, ?_⟩))
  rcases hend with ⟨-, rfl, h34, hrt⟩ | ⟨h3, hrt⟩
  · -- hashbrown's empty table
    have hrt' := hsafe hrt
    have hgr := (he.consts argsConsts[0] (List.getElem_mem ..)).1
    have hcl := Entry.clean_of_area hgr
    have hfr := he.area_frame hgr (by decide)
    have hog := (he.consts argsConsts[0] (List.getElem_mem ..)).2.2.2
    refine fin hrt' ⟨hT.align, fun j hj => ?_,
      fun i _ hf => absurd hf (by simp [emptyTbl, RawTable.Full, HashTable.ctrlEmpty])⟩
      (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl, h34, hrt'.perm⟩)
    rw [← hT.ctrlBytes j hj]
    have hj16 : j < 16 := hj
    have hn2 := hcl.1
    unfold NoWrap at hn2
    have e : (g 34 + BitVec.ofNat 64 j).toNat = (addrOf emptyGroupLabel).toNat + j := by
      rw [h34]; exact toNat_add_ofNat _ _ (by simp only [argsConsts, List.getElem_cons_zero] at hn2; omega)
    have hn0 := he.frame_clean.1
    have hn1 := he.outNoWrap
    unfold NoWrap at hn0 hn1
    unfold Apart at hfr hog
    simp only [argsConsts, List.getElem_cons_zero] at hfr hog
    refine hkeep _ (fun i hi h => ?_) (fun i hi h => ?_)
    · have := congrArg BitVec.toNat h
      rw [e, toNat_add_ofNat _ _ (by omega)] at this
      omega
    · have := congrArg BitVec.toNat h
      simp only [Call.out] at this
      rw [e, toNat_add_ofNat _ _ (by omega)] at this
      omega
  · have hrt' := hsafe hrt
    have hq := List.mem_singleton_self (cellTableBlock (g 34) t.mask)
    have hnw := (hrt'.handed _ hq).2.1
    obtain ⟨b1, b2, -⟩ := blk_bounds hnw
    have h4 := HashTable.RawTable.capOf_lt t.mask
    have h5 := hrep.growth
    refine fin hrt' (hT.keep hnw fun a ha => ?_) (by omega) (by omega) (by omega)
      (.inr ⟨h3, hrt'.perm, hrt'.handed _ hq⟩)
    have hh := blk_heapish hrt ha
    exact hkeep a (fun i hi => heapish_not_clean hh he.frame_clean hi) fun i hi => heapish_not_clean hh he.out_clean hi

end

end ProverX64V3Clmul.Execute.SegRun.Args

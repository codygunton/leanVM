module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampBlock
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public import ProverAsm.Model.KeccakGkr.Open.StepSums

/-!
# `step_sums`' sums trampoline: `fold_group`'s calls (x86-64)

Block `b` of group `G` of task `t` calls `fold_group::<N>` for the group's `1`, `2`, `4` or `8`
slots (`N = groupChunks`, `8`, `16`, `32`, `64`) on the block's `64` steps from `512 t + 64 b`, into
`out` (the frame's `1536` bytes from `144`). The call meets `fold_group`'s contract
(`FoldGroupSpec`): its precondition (`FoldGroupPre`) from the job's memory, read back as in `d0`
(`get_d0_leaf`), and the call's arguments.

- `outE`: row `q` of the group's fold, entry `512 t + 64 b + stepOf q`'s (`fold_row`);
- `LR`: back from the call, `out` holding the fold;
- `fold_call`: the call rule for every `N`, from the leaf's registers and `FoldArgs`;
- `edge127`, `edge135`, `edge144`, `edge155`: the four calls.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' inLim_one eval_var)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (FoldGroupSpec FoldGroupPre FoldGroupPost FoldArgs
  FoldBitFoldAt ArgsFp DataFp ReadFp OutAt wordAt_of_byteOfs)
open ProverAsm.Statement.Commit (UsizeAt KsAt off)
open ProverAsm.Model.KeccakGkr (stepOf stepInv groupChunks foldGroup)

@[expose] public section

variable [Kraken.Labels]

/-- **Row `q` of group `G`'s fold** on the block from step `s`: entry `s + stepOf q`'s. -/
abbrev outE (x : Cx) (G s q : Nat) : LeanVM.Parameters.E :=
  x.y.groupAt (x.y.gs.getD G (0, [])) (s + stepOf q)

/-- **Back from `fold_group`** for block `b` of group `G` of task `t`: `L115`, and `out` holding
the group's fold on the block, row `q` at frame offset `144 + 24 q`. -/
def LR (x : Cx) (t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  L115 x t G b g d ∧ ∀ q < 64, BytesAt d.dmem (x.fb + BitVec.ofNat 64 (144 + 24 * q))
    (outE x G (512 * t + 64 * b) q).toBytes

end

public section

/-! ## The model's side -/

/-- **`fold_group`'s row `q` on the block from `s`** (a multiple of `64`) is the group's fold at
step `s + stepOf q`. -/
theorem fold_row (y : SumsLayout) (g : Nat × List Nat) {s q : Nat} (hs : s % 64 = 0)
    (hq : q < 64) :
    (foldGroup (groupChunks g.2.length) (ProverAsm.Model.KeccakGkr.BitFold.new (y.row g))
      y.committed y.n g.2 s).getD q 0 = y.groupAt g (s + stepOf q) := by
  have hl := ProverAsm.Model.KeccakGkr.stepOf_lt hq
  have h1 : (s + stepOf q) / 64 * 64 = s := by omega
  have h2 : (s + stepOf q) % 64 = stepOf q := by omega
  have h3 : stepInv (stepOf q) = q := ((ProverAsm.Model.KeccakGkr.stepOf_inv hq hl).mp rfl).symm
  simp only [SumsLayout.groupAt, h1, h2, h3]

/-- Bytes of `d` that `d'` has as well. -/
theorem bytesAt_move {d d' : DataMem} {a : BitVec 64} {l : List UInt8} (h : BytesAt d a l)
    (he : ∀ i < l.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a l := fun i hi ↦ (he i hi).trans (h i hi)

/-- **`committed`'s words as `fold_group` reads them** (`KsAt`), from its slice. -/
theorem flatMap_toBytes_length : ∀ ys : List LeanVM.Parameters.K,
    (ys.flatMap LeanVM.Parameters.K.toBytes).length = 8 * ys.length
  | [] => rfl
  | y :: ys => by
    rw [List.flatMap_cons, List.length_append, flatMap_toBytes_length ys, List.length_cons]
    simp only [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes,
      List.length_map, List.length_range]
    omega

theorem ksAt_of_slice {R : BitVec 64 → Prop} {d : DataMem} {cp : BitVec 64}
    {xs : List LeanVM.Parameters.K}
    (h : ProverAsm.Statement.SliceAt 8 8 (ProverAsm.Statement.KAt R) d cp.toNat xs) :
    KsAt d cp xs := by
  obtain ⟨-, -, hnw, hel⟩ := h
  have hlen := flatMap_toBytes_length
  refine ⟨hnw, fun i hi ↦ ?_⟩
  rw [hlen] at hi
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 8 ∧ i = 8 * j + c := ⟨i / 8, i % 8, by omega, by omega⟩
  have hj : j < xs.length := by omega
  have hk := (hel j hj).2.1 c (by simp [ProverAsm.Statement.leBytes]; omega)
  have ha : cp + BitVec.ofNat 64 (8 * j + c) =
      BitVec.ofNat 64 (cp.toNat + 8 * j) + BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := cp.isLt
    omega
  rw [ha, hk]
  have hg := FoldGroup.getElem_flatMap8 xs j c hj hc
  rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at hg
  rw [Option.some.inj hg]
  congr 1
  simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', ProverAsm.Model.KeccakGkr.toNat_byte _ hc, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul]
  norm_num [Nat.mod_mod]

end

/-! ## The bytes `fold_group` reads -/

public section

variable [Kraken.Labels] {x : Cx}

theorem R_fp {p : BitVec 64} (h : InRange x.y.fp (56 * x.y.gs.length) p) : SumsR x.y p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))

theorem R_bl {p : BitVec 64} (h : ∃ b ∈ x.y.foldBls, InRange b.1 b.2 p) : SumsR x.y p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))

theorem R_cp {p : BitVec 64} (h : InRange x.y.cp (8 * x.y.committed.size) p) : SumsR x.y p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))

theorem R_mask {p : BitVec 64} (h : ∃ N ∈ FoldGroup.chunkCounts, p = addrOf (FoldGroup.maskLabel N)) :
    SumsR x.y p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))))))

theorem R_sps {p : BitVec 64}
    (h : ∃ i < x.y.gs.length, InRange (x.y.sps.getD i 0) (8 * (x.y.gs.getD i (0, [])).2.length) p) :
    SumsR x.y p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))

omit [Kraken.Labels] in
/-- Group `G`'s blocks are among the folds' blocks. -/
theorem foldBl_mem (htns : x.y.tns.length = x.y.gs.length) {G : Nat} (hG : G < x.y.gs.length)
    {b : BitVec 64 × Nat}
    (hb : b ∈ foldBl (x.y.row (x.y.gs.getD G (0, []))) (x.y.tns.getD G (0, 0))) :
    b ∈ x.y.foldBls := by
  have htn : G < x.y.tns.length := by rw [htns]; exact hG
  refine List.mem_flatMap.mpr ⟨(x.y.gs.getD G (0, []), x.y.tns.getD G (0, 0)), ?_, hb⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htn, Option.getD_some]
  exact List.mem_iff_getElem.mpr ⟨G, by simp [hG, htn], by simp⟩

end

/-! ## The call rule -/

public section

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-- **A byte of the callee's stack or return address** (`S'` bytes below the frame's base) is one
of the claim's stack. -/
theorem scratchRet_callee {S' : Nat} (hS' : S' + fsz ≤ x.S) {m : MachineData}
    (hrsp : rspOf m = x.fb) {p : BitVec 64} (hp : scratchRet m S' p) : scratchRet x.m0 x.S p := by
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hfb := fb_toNat hx
  unfold scratchRet InRange at *
  rw [hrsp] at hp
  simp only [fsz] at *
  bv_omega

omit [Host] hx in
/-- A stack argument's byte is none of `out`'s. -/
theorem frame_args_out (a : BitVec 64) {j : Nat} (hj : j < 16) :
    ¬ InRange (a + BitVec.ofNat 64 144) 1536 (a + BitVec.ofNat 64 (8 + j)) := by
  unfold InRange
  bv_omega

omit [Host] hx in
/-- `out`'s bytes are the frame's. -/
theorem out_frame {p : BitVec 64} (hp : InRange (x.fb + BitVec.ofNat 64 144) 1536 p) :
    InRange x.fb (fsz + 8) p := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  rw [add_add]
  exact inRange_of_lt _ (by simp only [fsz]; omega)

/-- **A byte the job reads** is none of the callee's stack and none of `out`. -/
theorem R_apart {S' : Nat} (hS' : S' + fsz ≤ x.S) {m : MachineData} (hrsp : rspOf m = x.fb)
    {p : BitVec 64} (hR : SumsR x.y p) :
    ¬ scratchRet m S' p ∧ ¬ InRange (x.fb + BitVec.ofNat 64 144) 1536 p :=
  ⟨fun h ↦ hx.J p (scratchRet_callee hx hS' hrsp h) (.inl hR),
    fun h ↦ hx.J p (frame_scratch' hx (out_frame h)) (.inl hR)⟩

/-- **A byte of `memset`'s GOT slot** is none of the callee's stack and none of `out`. -/
theorem got_apart {S' : Nat} (hS' : S' + fsz ≤ x.S) {m : MachineData} (hrsp : rspOf m = x.fb)
    {p : BitVec 64} (hp : InRange (gotAddr "memset") 8 p) :
    ¬ scratchRet m S' p ∧ ¬ InRange (x.fb + BitVec.ofNat 64 144) 1536 p := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  exact ⟨fun h ↦ got_notScratch hx hj (scratchRet_callee hx hS' hrsp h),
    fun h ↦ got_notScratch hx hj (frame_scratch' hx (out_frame h))⟩

omit hx in
/-- **A byte at a leaf** from a cut whose dirty range is the frame, the leaf's writes in the frame:
as at the entry, if it is no byte of the frame, the buffer or the outer memory and was data
memory. -/
theorem get_m0_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} {S : SState} (hA : At2 k x.m0 fsz x.Out x.BufH A P g st)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hdA : A.dirty = dirtyF)
    (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S limF = true) {p : BitVec 64}
    (hf : ¬ InRange x.fb (fsz + 8) p) (hb : ¬ x.Buf p) (ho : ¬ x.Out p)
    (hs : (x.m0.dmem.get? p).isSome) : d.dmem.get? p = x.m0.dmem.get? p := by
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  have hl : ∀ lim, (lim = limF ∨ lim = dirtyF) → ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ fsz + 8 := by
    rintro lim (rfl | rfl) q hq <;>
      (simp only [limF, dirtyF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩)
  rw [hm.sameOutside_within hA.wf hw p fun h ↦ hf (inLim_one h0 (hl _ (.inl rfl)) h)]
  show st.data.dmem.get? p = _
  rw [hA.frame p fun h ↦ ?_]
  rcases h with h | h | h | h
  · rw [hdA] at h; exact hf (inLim_one h0 (hl _ (.inr rfl)) h)
  · exact hb h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hs; cases hs

/-- **`fold_group::<N>`'s call** for block `b` of group `G` (`n` slots, `N = groupChunks n`) of task
`t`, from a cut `A` over the frame to its return cut `B`: the leaf's registers RDI the group's
`BitFold`, RSI and RDX `committed`, RCX `n`, R8 the slots' array (for `N ≠ 8`), and `FoldArgs`
from the slots' words. Then the machine is at `B` with `out` holding the group's fold on the block
(`LR`), or at a stop entry. -/
theorem fold_call {A B : Cut2} {N : Nat} {t G b n Sf : Nat} {g : Nat → BitVec 64}
    {st st1 : MachineState} {S0 : SState} {i : Nat}
    (hA : At2 k x.m0 fsz x.Out x.BufH A (PL x (LC x t G b n)) g st)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hdA : A.dirty = dirtyF)
    (hm : Match (A.envAt k g st.data) S0 st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call (FoldGroup.label N) i)) (hi : B.i = i)
    (hok : callOk2 [] [] [] A B 11 S0 limF climOut [] = true)
    (hcov : (A.dirty ++ limF ++ climOut).all (covered [] [] A B) = true)
    (hrsp : S0.reg .rsp = some (.ptr 0 0))
    (hBrs : B.rs.length ≤ 11) (hBal : B.aliases = []) (hbd : B.bounds = [])
    (hreg : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) → r ≠ 0 →
      ∀ j < n, ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 j))
    (hfold : FoldGroupSpec N Sf) (hSf : Sf + fsz ≤ x.S) (hN : N = groupChunks n)
    (hrdi : reg st1.data .rdi = x.y.fp + BitVec.ofNat 64 (56 * G))
    (hrsi : reg st1.data .rsi = x.y.cp)
    (hrdx : (reg st1.data .rdx).toNat = x.y.committed.size)
    (hrcx : (reg st1.data .rcx).toNat = x.y.n)
    (hr8 : N ≠ 8 → reg st1.data .r8 = x.y.sps.getD G 0)
    (hargs : (∀ j < n, UsizeAt st1.data.dmem (x.y.sps.getD G 0 + BitVec.ofNat 64 (8 * j))
        ((x.y.gs.getD G (0, [])).2.getD j 0)) →
      FoldArgs N (x.y.gs.getD G (0, [])).2 (512 * t + 64 * b) (x.fb + BitVec.ofNat 64 144)
        st1.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k x.m0 fsz x.Out x.BufH B (PL x (LR x t G b)) (gC [] [] [] (A.envAt k g st.data) st2.data)
        st2 ∨ ProverAsm.Statement.AtAllocFailure st2) st1 := by
  obtain ⟨⟨hv, hdf, -⟩, hL115, -, hlen⟩ := hA.p
  obtain ⟨⟨hst, htl, h50⟩, h51, h52, h53, h54, h55, hG, h44, h46, h47, h48, h49, h56, h57, hb8,
    hbuf⟩ := hL115
  subst hlen hN
  set gG := x.y.gs.getD G (0, []) with hgG
  have hmemG : gG ∈ x.y.gs := by
    rw [hgG, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG]; exact List.getElem_mem hG
  have h1248 := stepGroups_len (ws := x.y.wts) (by rw [← hx.mem.gs]; exact hmemG)
  have hN8 : groupChunks gG.2.length = 8 * gG.2.length := groupChunks_eq h1248
  have hNmem : groupChunks gG.2.length ∈ FoldGroup.chunkCounts := by
    rw [hN8]; rcases h1248 with h | h | h | h <;> simp [FoldGroup.chunkCounts, h]
  have hrow : (x.y.row gG).size = 64 * gG.2.length := groupRow_size _ _
  have hnc : (x.y.row gG).size / 8 = groupChunks gG.2.length := by rw [hrow, hN8]; omega
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf st1.data = x.fb := rsp_leaf hA hA0 hm hrsp
  have hw : writesWithin S0 limF = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hsz : x.y.cp.toNat + 8 * x.y.committed.size ≤ 2 ^ 64 := by
    have := hx.mem.committed.2.2.1
    rwa [Array.length_toList] at this
  have hstart : 512 * t + 64 * b < x.y.n := by
    have := stop_le hx
    have : 512 * x.c.stop ≤ x.y.n := by
      have := Nat.div_mul_le_self x.y.n 512; omega
    omega
  -- The job's bytes at the leaf, as in `d0`.
  have E1 : ∀ p, SumsR x.y p → (x.d0.get? p).isSome → st1.data.dmem.get? p = x.d0.get? p :=
    fun p hR hs ↦ get_d0_leaf hx hA hA0 hdA hm hw hR hs
  have mv : ∀ {a : BitVec 64} {l : List UInt8}, BytesAt x.d0 a l →
      (∀ j < l.length, SumsR x.y (a + BitVec.ofNat 64 j)) → BytesAt st1.data.dmem a l :=
    fun h hR ↦ bytesAt_move h fun j hj ↦ E1 _ (hR j hj) (by rw [h j hj]; rfl)
  have mvU : ∀ {a : BitVec 64} {v : Nat}, UsizeAt x.d0 a v →
      (∀ j < 8, SumsR x.y (a + BitVec.ofNat 64 j)) → UsizeAt st1.data.dmem a v :=
    fun h hR ↦ ⟨h.1, mv h.2 fun j hj ↦ hR j (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hj)⟩
  -- Group `G`'s `BitFold`.
  have hfp := hx.mem.folds.1
  obtain ⟨-, -, -, -, u32, u40, u48, -, hnib⟩ := hx.mem.folds.2 G hG
  rw [hnc] at u40 u48 hnib
  have hRf : ∀ o j, o + j < 56 →
      SumsR x.y (x.y.fp + BitVec.ofNat 64 (56 * G) + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o j h ↦ by rw [add_add, add_add]; exact R_fp (inRange_of_lt _ (by omega))
  have hnibB : (x.y.tns.getD G (0, 0)).2.toNat + 64 * (24 * groupChunks gG.2.length) ≤ 2 ^ 64 ∧
      ∀ p, InRange (x.y.tns.getD G (0, 0)).2 (64 * (24 * groupChunks gG.2.length)) p →
        SumsR x.y p := by
    have hb : ((x.y.tns.getD G (0, 0)).2, 64 * (24 * ((x.y.row gG).size / 8))) ∈ x.y.foldBls :=
      foldBl_mem hx.mem.tns hG (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rw [hnc] at hb
    exact ⟨hx.mem.foldNw _ hb, fun p hp ↦ R_bl ⟨_, hb, hp⟩⟩
  have hfold1 : FoldBitFoldAt st1.data.dmem (groupChunks gG.2.length)
      (x.y.fp + BitVec.ofNat 64 (56 * G)) (x.y.tns.getD G (0, 0)).2 (x.y.row gG).toList := by
    refine ⟨mvU u32 fun j hj ↦ hRf 32 j (by omega), mvU u40 fun j hj ↦ hRf 40 j (by omega),
      mvU u48 fun j hj ↦ hRf 48 j (by omega), ?_, hnibB.1, fun e he h hh j hj ↦ ?_⟩
    · unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [Array.toArray_toList]
      have hv := hnib e he h hh j hj
      rw [E1 _ (hnibB.2 _ (inRange_of_lt _ (by omega))) (by rw [hv]; rfl), hv]
  -- `committed`.
  have hks0 := ksAt_of_slice hx.mem.committed
  have hks : KsAt st1.data.dmem x.y.cp x.y.committed.toList :=
    ⟨hks0.1, mv hks0.2 fun j hj ↦ R_cp (inRange_of_lt _ (by
      rw [flatMap_toBytes_length, Array.length_toList] at hj; exact hj))⟩
  -- The group's slots' words.
  obtain ⟨-, -, -, hsp⟩ := hx.mem.groups.2 G hG
  have hslots : ∀ j < gG.2.length, UsizeAt st1.data.dmem (x.y.sps.getD G 0 + BitVec.ofNat 64 (8 * j))
      (gG.2.getD j 0) := fun j hj ↦ by
    rw [show gG.2.getD j 0 = gG.2[j] by simp [hj]]
    exact mvU (hsp.2 j hj) fun c hc ↦ R_sps ⟨G, hG, by
      rw [add_add]; exact inRange_of_lt _ (show 8 * j + c < 8 * gG.2.length by omega)⟩
  -- `memset`'s GOT slot.
  have hgot := hx.rtAt.2.2.1 "memset" (by simp [runtimeSyms])
  have hgotB : ∀ j < 8, st1.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j) =
      x.m0.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j) := fun j hj ↦
    get_m0_leaf hA hA0 hdA hm hw (fun h ↦ got_notScratch hx hj (frame_scratch' hx h))
      (fun hb ↦ (hx.offRt _ (.inl (.inr hb))).2.1 "memset" (by simp [runtimeSyms]) j hj
        (ProverAsm.Witness.X64.Tramp.inRange_one.mpr rfl))
      (got_notOut hx hj) (hgot.1.1 j hj)
  -- The data `fold_group` reads: the job's or `memset`'s GOT slot.
  have hdata : ∀ p, DataFp (groupChunks gG.2.length) (x.y.fp + BitVec.ofNat 64 (56 * G))
      (x.y.tns.getD G (0, 0)).2 x.y.cp x.y.committed.toList.length p →
      SumsR x.y p ∨ InRange (gotAddr "memset") 8 p := by
    intro p hp
    rcases hp with h | h | h | h | h
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
      exact .inl (hRf 32 j (by omega))
    · exact .inl (hnibB.2 p h)
    · rw [Array.length_toList] at h; exact .inl (R_cp h)
    · exact .inl (R_mask ⟨_, hNmem, h⟩)
    · exact .inr h
  have hfb := fb_toNat hx
  have hf144 := fb_add_toNat hx (i := 144) (by decide)
  have hs1 := hx.st.1
  have hs2 := hx.st.2.1
  have hS := hx.hS
  -- The precondition.
  have hpre : FoldGroupPre (groupChunks gG.2.length) Sf (x.y.row gG).toList x.y.committed.toList
      x.y.n gG.2 (512 * t + 64 * b) (x.fb + BitVec.ofNat 64 144) st1.data := by
    refine ⟨(x.y.tns.getD G (0, 0)).2, ?_⟩
    dsimp only
    rw [hrdi, hrsi]
    refine ⟨stack_callee hx hSf hrsp1 hk1, hm.df.trans hdf, ?_, hfold1, hks,
      by rw [Array.length_toList]; exact hrdx, hrcx, hargs hslots, fun s hs ↦ ?_, ?_, ?_,
      hgot.2.1, VTramp.mapped_from (frame_mapped hx hk1) (by decide), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Array.length_toList, hrow, hN8]; omega
    · -- Each slot's words are inside `committed`.
      have hsl := hx.mem.slots gG hmemG s hs
      have h1 : s * x.y.n + (512 * t + 64 * b) < (s + 1) * x.y.n :=
        lt_of_lt_of_eq (Nat.add_lt_add_left hstart _) (Nat.succ_mul s x.y.n).symm
      exact lt_of_lt_of_le h1 (hsl.trans (by omega))
    · -- The mask.
      have hc := (hx.mem.masks _ hNmem).1.byte (i := 0) (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hc
      rw [E1 _ (R_mask ⟨_, hNmem, rfl⟩) (by rw [hc]; rfl), hc]
      rfl
    · -- `memset`'s address in its GOT slot.
      exact ⟨fun j hj ↦ hk1 _ (hgot.1.1 j hj), by
        rw [← hgot.1.2]; exact ProverAsm.Runtime.wordOf_congr hgotB⟩
    · show (x.fb + BitVec.ofNat 64 144).toNat + 64 * 24 ≤ 2 ^ 64
      rw [hf144]; simp only [fsz] at *; omega
    · show _ ∨ _
      rw [hrsp1, hf144, hfb]
      right; simp only [fsz] at *; omega
    · -- What it reads is none of its stack and none of `out`.
      intro p hp
      rcases hp with hd | ha
      · rcases hdata p hd with hR | hg
        · exact R_apart hx hSf hrsp1 hR
        · exact got_apart hx hSf hrsp1 hg
      · rcases ha with ha | ⟨hne, ha⟩
        · rw [hrsp1] at ha
          obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange ha
          rw [add_add]
          have hj' := fb_add_toNat hx (i := 8 + j) (by simp only [fsz]; omega)
          constructor
          · unfold scratchRet InRange
            rw [hrsp1]
            simp only [fsz] at *
            bv_omega
          · exact frame_args_out _ hj
        · rw [hr8 hne, hN8, Nat.mul_div_cancel_left _ (by decide)] at ha
          exact R_apart hx hSf hrsp1 (R_sps ⟨G, hG, ha⟩)
    · -- Its arguments are none of its data.
      intro p hp hd
      rcases hp with ha | ⟨hne, ha⟩
      · rw [hrsp1] at ha
        obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange ha
        rw [add_add] at hd
        have hs := frame_scratch hx (i := 8 + j) (by simp only [fsz]; omega)
        rcases hdata _ hd with hR | hg
        · exact hx.J _ hs (.inl hR)
        · obtain ⟨j', hj', he⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hg
          rw [he] at hs
          exact got_notScratch hx hj' hs
      · rw [hr8 hne, hN8, Nat.mul_div_cancel_left _ (by decide)] at ha
        have := hx.mem.spsApart G hG p ha
        rw [Array.length_toList] at hd
        exact this hd
    · -- `out` is none of its stack.
      intro p hp
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
      rw [add_add]
      exact frame_not_callee hx hSf hrsp1 (by simp only [fsz, FoldGroup.outBytes] at hj ⊢; omega)
  -- Each slot's `64` words from the block's first step are inside `committed`.
  have hbound : ∀ s ∈ gG.2, s * x.y.n + (512 * t + 64 * b) + 64 ≤ x.y.committed.toList.length := by
    intro s hs
    have hsl := hx.mem.slots gG hmemG s hs
    have h64 : 512 * t + 64 * b + 64 ≤ x.y.n := by
      have := stop_le hx
      have : 512 * x.c.stop ≤ x.y.n := by have := Nat.div_mul_le_self x.y.n 512; omega
      omega
    rw [Array.length_toList]
    have : (s + 1) * x.y.n = s * x.y.n + x.y.n := Nat.succ_mul s x.y.n
    omega
  refine call_out hx hA hA0 hm hpc (S' := Sf)
    (Pc := fun m ↦ FoldGroupPre (groupChunks gG.2.length) Sf (x.y.row gG).toList
      x.y.committed.toList x.y.n gG.2 (512 * t + 64 * b) (x.fb + BitVec.ofNat 64 144) m ∧
      ∀ s ∈ gG.2, s * x.y.n + (512 * t + 64 * b) + 64 ≤ x.y.committed.toList.length)
    (Qc := FoldGroupPost (groupChunks gG.2.length) Sf (x.y.row gG).toList x.y.committed.toList
      x.y.n gG.2 (512 * t + 64 * b) (x.fb + BitVec.ofNat 64 144))
    (fun m h ↦ hfold _ _ _ _ _ _ m h) ⟨hpre, hbound⟩ hi hok hcov hrsp (by decide) hBrs hBal hbd hSf hreg
    (fun m' hq ↦ ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩) fun st2 hq hb ↦ ?_
  have hg0 : gC [] [] [] (A.envAt k g st.data) st2.data = g := funext fun _ ↦ rfl
  rw [hg0]
  refine ⟨⟨⟨hst, htl, h50⟩, h51, h52, h53, h54, h55, hG, h44, h46, h47, h48, h49, h56, h57, hb8,
    bufAt_congr hbuf hb⟩, fun q hq' ↦ ?_⟩
  have ho : BytesAt st2.data.dmem (x.fb + BitVec.ofNat 64 (144 + 24 * q))
      ((foldGroup (groupChunks gG.2.length)
        (ProverAsm.Model.KeccakGkr.BitFold.new (x.y.row gG).toList.toArray)
        x.y.committed.toList.toArray x.y.n gG.2 (512 * t + 64 * b)).getD q 0).toBytes := by
    rw [← add_add]; exact hq.1 q hq'
  rw [Array.toArray_toList, Array.toArray_toList, fold_row x.y gG (by omega) hq'] at ho
  exact ho


/-! ## The four calls -/

omit hx in
/-- A call leaf's arguments in RDI, RSI, RDX and RCX: the group's `BitFold`, `committed`, `n`. -/
theorem call_regs {A : Cut2} {g : Nat → BitVec 64}
    {st : MachineState} {S0 : SState} {d : MachineData} {G : Nat}
    (hm : Match (A.envAt k g st.data) S0 d) (hv : VG x g)
    (h49 : g 49 = x.y.fp + BitVec.ofNat 64 (56 * G)) (hsz : x.y.committed.size < 2 ^ 64)
    (hn : x.y.n < 2 ^ 64)
    (a1 : S0.reg .rdi = some (.var 49)) (a2 : S0.reg .rsi = some (.var 33))
    (a3 : S0.reg .rdx = some (.var 34)) (a4 : S0.reg .rcx = some (.var 32)) :
    reg d .rdi = x.y.fp + BitVec.ofNat 64 (56 * G) ∧ reg d .rsi = x.y.cp ∧
      (reg d .rdx).toNat = x.y.committed.size ∧ (reg d .rcx).toNat = x.y.n := by
  have e1 : reg d .rdi = g 49 := hm.regs .rdi _ a1
  have e2 : reg d .rsi = g 33 := hm.regs .rsi _ a2
  have e3 : reg d .rdx = g 34 := hm.regs .rdx _ a3
  have e4 : reg d .rcx = g 32 := hm.regs .rcx _ a4
  rw [e1, e2, e3, e4, h49, hv 33 (by decide) (by decide) (by decide),
    hv 34 (by decide) (by decide) (by decide), hv 32 (by decide) (by decide) (by decide)]
  exact ⟨rfl, rfl, VTramp.toNat_ofNat_lt hsz, VTramp.toNat_ofNat_lt hn⟩

omit hx in
/-- **A word a leaf wrote in the frame**, at offset `o`. -/
theorem frame_word {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {S0 : SState} {d : MachineData}
    (hA : At2 k x.m0 fsz x.Out x.BufH A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S0 d) {o : Nat} (ho : o + 8 ≤ fsz + 8) {v : Sym}
    (hw : ∀ i < 8, findWrite 0 (o + i) S0.mem = some (v, i)) :
    WordAt d.dmem (x.fb + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat :=
  wordAt_of_byteOfs (hm.bytesAt_write (region0 hA0 hA.fixed) ho hw)

omit hx in
/-- A pointer into the frame, at a cut whose region `0` is the frame. -/
theorem ptr0_144 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out x.BufH A P g st)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) :
    (Sym.ptr 0 144).eval (A.envAt k g st.data) = x.fb + BitVec.ofNat 64 144 := by
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 144 = _
  rw [Env.base_eq (region0 hA0 hA.fixed)]
  rfl

theorem size_lt : x.y.committed.size < 2 ^ 64 := by
  have := hx.mem.committed.2.2.1
  rw [Array.length_toList] at this
  have := x.y.cp.isLt
  omega

theorem blk_lt {t b : Nat} (ht : t < x.c.stop) (hb : b < 8) : 512 * t + 64 * b < 2 ^ 64 := by
  have := stop_le hx
  have := n_lt hx
  have : 512 * x.c.stop ≤ x.y.n := by have := Nat.div_mul_le_self x.y.n 512; omega
  omega

theorem rsp24 : x.fb.toNat + 24 ≤ 2 ^ 64 := by
  have := fb_toNat hx
  have := hx.st.2.1
  have := hx.hS
  have := hx.st.1
  simp only [fsz] at *
  omega

/-- **`fold_group::<32>`**, four slots (`c127` to `c133`). -/
theorem edge127 (hp : Placed code k) {Sf : Nat} (hfold : FoldGroupSpec 32 Sf)
    (hSf : Sf + fsz ≤ x.S) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c127 (PL x (LC x t G b 4)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g',
      At2 k x.m0 fsz x.Out x.BufH c133 (PL x (LR x t G b)) g' st') ∨ ProverAsm.Statement.AtAllocFailure st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨⟨-, htl, -⟩, -, -, -, -, -, hG, -, h46, -, -, h49, -, -, hb8, -⟩, h59,
    hlen⟩ := hA.p
  refine At2.walk hp hA w127 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ok_w127_args
  have hrsp1 := rsp_leaf hA rfl hm ok_w127.2.2
  obtain ⟨r1, r2, r3, r4⟩ := call_regs hm hv h49 (size_lt hx) (n_lt hx) a1 a2 a3 a4
  have r8 : reg st1.data .r8 = x.y.sps.getD G 0 := (hm.regs .r8 _ a5).trans h46
  have r9 : reg st1.data .r9 = BitVec.ofNat 64 (512 * t + 64 * b) := (hm.regs .r9 _ a6).trans h59
  have hw := frame_word hA rfl hm (o := 8) (by decide) a7
  rw [ptr0_144 hA rfl] at hw
  obtain ⟨-, -, -, hsp⟩ := hx.mem.groups.2 G hG
  refine (fold_call hx hA rfl rfl hm (N := 32) hpc rfl ok_w127.1 ok_w127.2.1 ok_w127.2.2
    (by decide) rfl rfl (regsB_noScratch hx rfl hA.fixed hv) hfold hSf (by decide) r1 r2 r3 r4
    (fun _ ↦ r8) fun hsl ↦ ?_).mono fun _ h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  show (x.y.gs.getD G (0, [])).2.length = 32 / 8 ∧ (rspOf st1.data).toNat + 24 ≤ 2 ^ 64 ∧
    (NoWrap (reg st1.data .r8) (8 * (x.y.gs.getD G (0, [])).2.length) ∧
      (∀ i < (x.y.gs.getD G (0, [])).2.length, UsizeAt st1.data.dmem (reg st1.data .r8 + BitVec.ofNat 64 (8 * i))
        ((x.y.gs.getD G (0, [])).2.getD i 0)) ∧
      (reg st1.data .r9).toNat = 512 * t + 64 * b ∧
      WordAt st1.data.dmem (rspOf st1.data + 8#64) 8 (x.fb + BitVec.ofNat 64 144).toNat)
  rw [r8, r9, hrsp1]
  exact ⟨by rw [hlen], rsp24 hx, hsp.1, (by rw [hlen]; exact hsl), VTramp.toNat_ofNat_lt (blk_lt hx htl hb8), hw⟩

/-- **`fold_group::<16>`**, two slots (`c135` to `c142`). -/
theorem edge135 (hp : Placed code k) {Sf : Nat} (hfold : FoldGroupSpec 16 Sf)
    (hSf : Sf + fsz ≤ x.S) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c135 (PL x (LC x t G b 2)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g',
      At2 k x.m0 fsz x.Out x.BufH c142 (PL x (LR x t G b)) g' st') ∨ ProverAsm.Statement.AtAllocFailure st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨⟨-, htl, -⟩, -, -, -, -, -, hG, -, h46, -, -, h49, -, -, hb8, -⟩, h59,
    hlen⟩ := hA.p
  refine At2.walk hp hA w135 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ok_w135_args
  have hrsp1 := rsp_leaf hA rfl hm ok_w135.2.2
  obtain ⟨r1, r2, r3, r4⟩ := call_regs hm hv h49 (size_lt hx) (n_lt hx) a1 a2 a3 a4
  have r8 : reg st1.data .r8 = x.y.sps.getD G 0 := (hm.regs .r8 _ a5).trans h46
  have r9 : reg st1.data .r9 = BitVec.ofNat 64 (512 * t + 64 * b) := (hm.regs .r9 _ a6).trans h59
  have hw := frame_word hA rfl hm (o := 8) (by decide) a7
  rw [ptr0_144 hA rfl] at hw
  obtain ⟨-, -, -, hsp⟩ := hx.mem.groups.2 G hG
  refine (fold_call hx hA rfl rfl hm (N := 16) hpc rfl ok_w135.1 ok_w135.2.1 ok_w135.2.2
    (by decide) rfl rfl (regsB_noScratch hx rfl hA.fixed hv) hfold hSf (by decide) r1 r2 r3 r4
    (fun _ ↦ r8) fun hsl ↦ ?_).mono fun _ h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  show (x.y.gs.getD G (0, [])).2.length = 16 / 8 ∧ (rspOf st1.data).toNat + 24 ≤ 2 ^ 64 ∧
    (NoWrap (reg st1.data .r8) (8 * (x.y.gs.getD G (0, [])).2.length) ∧
      (∀ i < (x.y.gs.getD G (0, [])).2.length, UsizeAt st1.data.dmem (reg st1.data .r8 + BitVec.ofNat 64 (8 * i))
        ((x.y.gs.getD G (0, [])).2.getD i 0)) ∧
      (reg st1.data .r9).toNat = 512 * t + 64 * b ∧
      WordAt st1.data.dmem (rspOf st1.data + 8#64) 8 (x.fb + BitVec.ofNat 64 144).toNat)
  rw [r8, r9, hrsp1]
  exact ⟨by rw [hlen], rsp24 hx, hsp.1, (by rw [hlen]; exact hsl), VTramp.toNat_ofNat_lt (blk_lt hx htl hb8), hw⟩

/-- **`fold_group::<8>`**, one slot (`c144` to `c153`): R8 the slot, region `11`'s word. -/
theorem edge144 (hp : Placed code k) {Sf : Nat} (hfold : FoldGroupSpec 8 Sf)
    (hSf : Sf + fsz ≤ x.S) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c144 (PL x (LC x t G b 1)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g',
      At2 k x.m0 fsz x.Out x.BufH c153 (PL x (LR x t G b)) g' st') ∨ ProverAsm.Statement.AtAllocFailure st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨⟨-, htl, -⟩, -, -, -, -, -, hG, -, h46, -, -, h49, -, -, hb8, -⟩, h59,
    hlen⟩ := hA.p
  refine At2.walk hp hA w144 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ok_w144_args
  have hrsp1 := rsp_leaf hA rfl hm ok_w144.2.2
  obtain ⟨r1, r2, r3, r4⟩ := call_regs hm hv h49 (size_lt hx) (n_lt hx) a1 a2 a3 a4
  have r9 : reg st1.data .r9 = BitVec.ofNat 64 (512 * t + 64 * b) := (hm.regs .r9 _ a6).trans h59
  have hw := frame_word hA rfl hm (o := 8) (by decide) a7
  rw [ptr0_144 hA rfl] at hw
  obtain ⟨-, -, -, hsp⟩ := hx.mem.groups.2 G hG
  have hreg : (c144.envAt k g st.data).regions = x.regsB ++ [(g 46, 8)] :=
    regionsJ hx rfl hA.fixed hv
  -- R8: the slot, loaded from region `11`.
  have hb11 : (c144.envAt k g st.data).base 11 + BitVec.ofNat 64 0 =
      x.y.sps.getD G 0 + BitVec.ofNat 64 (8 * 0) := by
    rw [Env.base_eq (b := g 46) (n := 8) (by rw [hreg]; rfl), h46]
  have hl0 : 0 < (x.y.gs.getD G (0, [])).2.length := by rw [hlen]; decide
  have r8 : reg st1.data .r8 = BitVec.ofNat 64 (x.y.gs.getD G (0, [])).2[0] :=
    (hm.regs .r8 _ a5).trans (load_d0 hx hA rfl rfl hb11 (hsp.2 0 hl0) fun i hi ↦
      R_sps ⟨G, hG, by rw [add_add]; exact inRange_of_lt _ (by omega)⟩)
  have hlt := (hsp.2 0 hl0).1
  refine (fold_call hx hA rfl rfl hm (N := 8) hpc rfl ok_w144.1 ok_w144.2.1 ok_w144.2.2
    (by decide) rfl rfl (fun r b' n' hb' hr j hj hs ↦ ?_) hfold hSf (by decide) r1 r2 r3 r4
    (fun h ↦ absurd rfl h) fun _ ↦ ?_).mono fun _ h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  · -- No region is the claim's stack: the slot is a byte the job reads.
    rw [hreg] at hb'
    by_cases h11 : r < 11
    · rw [List.getElem?_append_left (by simpa [regsB] using h11)] at hb'
      exact regsB_noScratch hx (c := c115) (k := k) (d := st.data) rfl hA.fixed hv r b' n'
        (by rw [show (c115.envAt k g st.data).regions = x.regsB from
          regions_rsB rfl hA.fixed hv hx.rdi]; exact hb') hr j hj hs
    · rw [List.getElem?_append_right (by simpa [regsB] using h11)] at hb'
      have hr11 : r - x.regsB.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp hb').1
        simp only [List.length_singleton] at this
        omega
      rw [hr11] at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact hx.J _ hs (.inl (R_sps ⟨G, hG, by rw [h46]; exact inRange_of_lt _ (by omega)⟩))
  · show (x.y.gs.getD G (0, [])).2.length = 8 / 8 ∧ (rspOf st1.data).toNat + 24 ≤ 2 ^ 64 ∧
      ((reg st1.data .r8).toNat = (x.y.gs.getD G (0, [])).2.getD 0 0 ∧
        (reg st1.data .r9).toNat = 512 * t + 64 * b ∧
        WordAt st1.data.dmem (rspOf st1.data + 8#64) 8 (x.fb + BitVec.ofNat 64 144).toNat)
    rw [r8, r9, hrsp1]
    refine ⟨by rw [hlen], rsp24 hx, ?_, VTramp.toNat_ofNat_lt (blk_lt hx htl hb8), hw⟩
    rw [VTramp.toNat_ofNat_lt hlt]
    generalize (x.y.gs.getD G (0, [])).2 = l at hl0 ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl0, Option.getD_some]

/-- **`fold_group::<64>`**, eight slots (`c155` to `c164`): R9 the slots' count, the block's first
step and `out` on the stack. -/
theorem edge155 (hp : Placed code k) {Sf : Nat} (hfold : FoldGroupSpec 64 Sf)
    (hSf : Sf + fsz ≤ x.S) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c155 (PL x (LC x t G b 8)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g',
      At2 k x.m0 fsz x.Out x.BufH c164 (PL x (LR x t G b)) g' st') ∨ ProverAsm.Statement.AtAllocFailure st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨⟨-, htl, -⟩, -, -, -, -, -, hG, -, h46, h47, -, h49, -, -, hb8, -⟩, h59,
    hlen⟩ := hA.p
  refine At2.walk hp hA w155 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ok_w155_args
  have hrsp1 := rsp_leaf hA rfl hm ok_w155.2.2
  obtain ⟨r1, r2, r3, r4⟩ := call_regs hm hv h49 (size_lt hx) (n_lt hx) a1 a2 a3 a4
  have r8 : reg st1.data .r8 = x.y.sps.getD G 0 := (hm.regs .r8 _ a5).trans h46
  have r9 : reg st1.data .r9 = BitVec.ofNat 64 (x.y.gs.getD G (0, [])).2.length :=
    (hm.regs .r9 _ a6).trans h47
  have hw8 := frame_word hA rfl hm (o := 8) (by decide) a7
  have hw16 := frame_word hA rfl hm (o := 16) (by decide) a8
  rw [ptr0_144 hA rfl] at hw16
  have e59 : (Sym.var 59).eval (c155.envAt k g st.data) = BitVec.ofNat 64 (512 * t + 64 * b) := h59
  rw [e59, VTramp.toNat_ofNat_lt (blk_lt hx htl hb8)] at hw8
  obtain ⟨-, -, -, hsp⟩ := hx.mem.groups.2 G hG
  refine (fold_call hx hA rfl rfl hm (N := 64) hpc rfl ok_w155.1 ok_w155.2.1 ok_w155.2.2
    (by decide) rfl rfl (regsB_noScratch hx rfl hA.fixed hv) hfold hSf (by decide) r1 r2 r3 r4
    (fun _ ↦ r8) fun hsl ↦ ?_).mono fun _ h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  show (x.y.gs.getD G (0, [])).2.length = 64 / 8 ∧ (rspOf st1.data).toNat + 24 ≤ 2 ^ 64 ∧
    ((reg st1.data .r9).toNat = (x.y.gs.getD G (0, [])).2.length ∧
      NoWrap (reg st1.data .r8) (8 * (x.y.gs.getD G (0, [])).2.length) ∧
      (∀ i < (x.y.gs.getD G (0, [])).2.length, UsizeAt st1.data.dmem (reg st1.data .r8 + BitVec.ofNat 64 (8 * i))
        ((x.y.gs.getD G (0, [])).2.getD i 0)) ∧
      WordAt st1.data.dmem (rspOf st1.data + 8#64) 8 (512 * t + 64 * b) ∧
      WordAt st1.data.dmem (rspOf st1.data + 16#64) 8 (x.fb + BitVec.ofNat 64 144).toNat)
  rw [r8, r9, hrsp1]
  exact ⟨by rw [hlen], rsp24 hx, VTramp.toNat_ofNat_lt (by rw [hlen]; decide), hsp.1, (by rw [hlen]; exact hsl), hw8,
    hw16⟩

end Cx

end

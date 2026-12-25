module

public import ProverAsm.Witness.X64.BlockLanes.LanesHead
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# `block_lanes_into`'s `lanes` closure: one word

From the word loop's head for lane `l` and word `w` (`Call.WordInv c l w`), the closure gathers the
64 rows of the lane and word into its frame (the walk `wG`), runs the swap loops for `j = 8, 4, 2,
1` (`w8` to `w1`, stages of `ProverAsm.Witness.X64.Transpose`), then the bounds check, the fix,
`transpose4` and the stores into the destination run (`wFix`, from `fT`, whose region `dstRegion`
is the run, writable). `word_spec`: the machine reaches the latch with `Call.Latch c l w`, the run
of lane `l` and word `w` the bit transpose of the rows (`Call.RunOk`).

- `gEnv`, `gEnv_wf`, `gEnv_match`, `gather_bit`: the gather's environment and its bits;
- `fEnv`, `fEnv_wf`, `fEnv_match`, `dst_bit`: the fix's, the destination's bits from the frame's;
- `fix_fail1`, `fix_fail2`: the failed bounds checks' conditions are false.
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1 ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Tpl Table TablesIn InTables tableAddr align_bound)
open ProverAsm.Witness.X64.Transpose (FrameRange)

@[expose] public section

section
variable [Kraken.Labels]

/-- The gather's ghosts: the word, the lane's rows' offset and the state. -/
def gVars (c : Call) (l w j : Nat) : BitVec 64 :=
  if j = 18 then BitVec.ofNat 64 w else if j = 19 then BitVec.ofNat 64 (4096 * l) else c.st

/-- The gather's environment at `d`: the frame, the constants and the rows. -/
def gEnv (c : Call) (l w : Nat) (d : MachineData) : Env :=
  blT.env d [(c.rows l w, rowsSize)] (gVars c l w)

/-- The fix's ghosts: the word, the destination's offset, the buffer and its length. -/
def fVars (c : Call) (l w j : Nat) : BitVec 64 :=
  if j = 18 then BitVec.ofNat 64 w else if j = 20 then BitVec.ofNat 64 ((25 * c.mm + l) * 512)
  else if j = 21 then c.dst else BitVec.ofNat 64 c.len

/-- The fix's regions at `d`: the frame, the constants and the destination run. -/
def fRegions (c : Call) (l w : Nat) (d : MachineData) : List (BitVec 64 × Nat) :=
  blT.regions d ++ [(c.D l w, 512)]

/-- The fix's environment at `d`. -/
def fEnv (c : Call) (l w : Nat) (d : MachineData) : Env := fT.env d (fRegions c l w d) (fVars c l w)

end

end

public section

/-! ## The gather -/

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

omit h [Kraken.Labels] in
theorem toNat_rows {l w : Nat} (hl : l < 25) (hw : w < 8) (hnw : NoWrap c.st 102400) :
    (c.rows l w).toNat = c.st.toNat + (4096 * l + 8 * w) := by
  unfold NoWrap at hnw
  exact toNat_add_ofNat _ _ (by omega)

/-- **The gather's environment is well formed**: the rows lie in the state, apart from the frame. -/
theorem gEnv_wf {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) : (gEnv c l w d).WFRo := by
  have hl := hi.hl; have hw := hi.hw
  have hr := toNat_rows hl hw h.stNW
  have hnw := h.stNW; unfold NoWrap at hnw
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  refine Transpose.env_wf (h.frameOk hi.base) fun e he ↦ ?_
  simp only [List.mem_singleton] at he
  subst he
  refine ⟨fun i hi' ↦ ?_, show (c.rows l w).toNat + 4040 ≤ 2 ^ 64 by omega, ?_⟩
  · rw [Call.rows, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hi.base.kept _ (h.stM _ (by simp only [rowsSize] at hi'; omega))
  · show Apart (rspOf d) 672 (c.rows l w) 4040
    rw [hi.base.rsp]
    refine Lanes.Call.apart_of_pointwise (show c.F.toNat + 672 ≤ 2 ^ 64 by omega)
      (show (c.rows l w).toNat + 4040 ≤ 2 ^ 64 by omega) (by decide) (by decide) fun p hp hq ↦ ?_
    rw [inRange_iff (by omega)] at hp
    rw [inRange_iff (by omega), hr] at hq
    refine (h.stack p (h.scratchRet_of (by omega) (by omega))).1 ?_
    rw [inRange_iff hnw]
    omega

omit h in
theorem gEnv_rows {l w : Nat} (d : MachineData) :
    (gEnv c l w d).regions[rowsRegion]? = some (c.rows l w, rowsSize) :=
  Transpose.env_regions_xs blT d 0

/-- **The template describes the word loop's head.** -/
theorem gEnv_match {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) : Match (gEnv c l w d) gS d := by
  have hok : ∀ p ∈ ptrRegs, Transpose.SymOk p.2 = true := by decide
  refine Transpose.tpl_match (h.frameOk hi.base) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ hw ↦ by cases hw)
    (fun _ hp ↦ by cases hp)
  · rcases List.mem_append.mp hp with hp | hp
    · rw [hi.base.ptrs p hp, Transpose.eval_symVal (hok p hp), hi.base.rsp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hi.rax
    · exact hi.lane.r13
    · exact hi.base.rcx
  · simp only [List.mem_singleton] at hp
    subst hp
    show rowsAddr.eval (gEnv c l w d) = (gEnv c l w d).base rowsRegion + BitVec.ofInt 64 0
    simp only [rowsAddr, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [Env.base_eq (gEnv_rows d), BitVec.ofInt_ofNat, BitVec.add_zero]
    show BitVec.ofNat 64 (4096 * l) + (c.st + BitVec.ofNat 64 w * BitVec.ofNat 64 8) =
      c.st + BitVec.ofNat 64 (4096 * l + 8 * w)
    rw [BitVec.ofNat_add, show BitVec.ofNat 64 (8 * w) = BitVec.ofNat 64 w * BitVec.ofNat 64 8 by
      rw [Nat.mul_comm, BitVec.ofNat_mul]]
    ring

/-- **A gathered bit** is its row's bit at the word loop's head. -/
theorem gather_bit {l w : Nat} {d d' : MachineData} (hi : c.WordInv l w d)
    (hm : Match (gEnv c l w d) wG.S0 d') {z b : Nat} (hz : z < 64) (hb : b < 64) :
    (word d'.dmem (rspOf d + BitVec.ofNat 64 (128 + 8 * z))).getLsbD b =
      (word d.dmem (c.rows l w + BitVec.ofNat 64 (64 * (gatherSrc wG.S0 z b).1))).getLsbD
        (gatherSrc wG.S0 z b).2 := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp wG_src z (List.mem_range.mpr hz)) b
    (List.mem_range.mpr hb)
  have hwf := h.gEnv_wf hi
  rw [Transpose.word_of_loadInt (hm.loadSym_ro hwf (r := 0) rfl
    (by simp only [blT, frameSize]; omega) (by decide)).1]
  unfold gatherSrc
  revert hall
  cases hs : Transpose.srcOf wG.S0 (128 + 8 * z) b with
  | none => simp
  | some t =>
    obtain ⟨r, o', c'⟩ := t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
    rw [show 64 * (o' / 64) = o' by omega]
    rw [Transpose.word_of_loadInt ((h.gEnv_match hi).load_mem0_ro hwf (gEnv_rows d)
      (by simp only [rowsSize]; omega) (by decide) (fun _ _ _ ↦ rfl)).1]
    unfold Transpose.srcOf at hs
    split at hs
    · rename_i r1 o1 n1 c1 he
      split at hs
      · rename_i hn
        subst hn
        cases hs
        have hb' : bitIs (loadSym wG.S0.mem 0 (128 + 8 * z) 8) b (.load rowsRegion o' 8, c') = true := by
          unfold bitIs; rw [he]; exact beq_self_eq_true _
        rw [getLsbD_of_bitIs _ hb hb']
        rfl
      · cases hs
    · cases hs

/-! ## The fix -/

/-- The destination run's address and its bound. -/
theorem D_toNat {l w : Nat} (hl : l < 25) (hw : w < 8) :
    (c.D l w).toNat = c.dst.toNat + 8 * ((25 * c.mm + l) * 512 + 64 * w) ∧
      (c.D l w).toNat + 512 ≤ 2 ^ 64 ∧ 8 * ((25 * c.mm + l) * 512 + 64 * w) + 512 ≤ dstBytes c.mm := by
  obtain ⟨e0, -⟩ := h.toNat_dst hl hw (show 0 < 64 by decide)
  obtain ⟨-, h63⟩ := h.toNat_dst hl hw (show 63 < 64 by decide)
  have hdnw := h.dstNW
  unfold NoWrap at hdnw
  have e : (c.D l w).toNat = (blDst c.dst c.mm l w 0).toNat := rfl
  rw [e, e0]
  generalize dstBytes c.mm = B at *
  generalize c.dst.toNat = D at *
  refine ⟨by omega, by omega, by omega⟩

/-- A destination run is apart from a constant. -/
theorem dst_apart_table {l w : Nat} (hl : l < 25) (hw : w < 8) {t : Table} (ht : t ∈ blTables) :
    Apart (c.D l w) 512 (tableAddr t) t.2.1.length := by
  have hnw := (h.tables t ht).2.1
  have hlen : 0 < t.2.1.length := by
    simp only [blTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [Lanes.qwordBytes]
  exact Lanes.Call.apart_of_pointwise (h.D_toNat hl hw).2.1 hnw (by decide) hlen fun p hp hq ↦
    (h.dsts p ⟨l, hl, w, hw, hp⟩).2.1 ⟨t, ht, hq⟩

/-- A destination run is apart from the frame. -/
theorem dst_apart_frame {l w : Nat} (hl : l < 25) (hw : w < 8) : Apart c.F 672 (c.D l w) 512 := by
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  have hFnw : c.F.toNat + 672 ≤ 2 ^ 64 := by omega
  refine Lanes.Call.apart_of_pointwise hFnw (h.D_toNat hl hw).2.1 (by decide) (by decide) fun p hp hq ↦ ?_
  rw [inRange_iff hFnw] at hp
  have := h.dst_not_stack (p := p) ⟨l, hl, w, hw, hq⟩
  omega

/-- **The fix's environment is well formed**: the destination run, writable, apart from the frame
and the constants. -/
theorem fEnv_wf {l w : Nat} {d : MachineData} (hb : c.Base d) (hl : l < 25) (hw : w < 8) :
    (fEnv c l w d).WFRo := by
  have hfo := h.frameOk hb
  obtain ⟨-, hDnw, hle⟩ := h.D_toNat hl hw
  have hDm : Mapped d.dmem (c.D l w) 512 := fun i hi ↦ by
    have hi' : (c.D l w + BitVec.ofNat 64 i) = c.dst + BitVec.ofNat 64 (8 * ((25 * c.mm + l) * 512 +
        64 * w + 0) + i) := by
      unfold Call.D blDst; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hi']
    exact hb.kept _ (h.dstM _ (by omega))
  have hcm := fun t (ht : t ∈ blTables) ↦ hfo.consts.mapped ht
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb1 hb2 ↦ ?_)
  · simp only [fRegions, Transpose.Setting.regions, Transpose.Setting.constRegions, List.cons_append,
      List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at he
    rcases he with rfl | ⟨t, ht, rfl⟩ | rfl
    · exact ⟨hfo.frame, hfo.noWrap⟩
    · exact ⟨hcm t ht, (hfo.consts.tables t ht).2.1⟩
    · exact ⟨hDm, hDnw⟩
  · have hr : r = 0 ∨ r = 6 := by
      have hlt := (List.getElem?_eq_some_iff.mp hb1).1
      simp only [fRegions, Transpose.Setting.regions, Transpose.Setting.constRegions, List.length_append,
        List.length_cons, List.length_map, List.length_nil, blT, blTables] at hlt
      have : r ∉ List.range' 1 5 := hro
      simp only [List.mem_range'_1] at this
      omega
    have hapF : ∀ t ∈ blTables, Apart (rspOf d) 672 (tableAddr t) t.2.1.length := hfo.consts.apart
    rw [hb.rsp] at hapF
    have hDF := h.dst_apart_frame hl hw
    have hDT := fun t (ht : t ∈ blTables) ↦ h.dst_apart_table hl hw ht
    rcases hr with rfl | rfl <;> rcases r' with _ | _ | _ | _ | _ | _ | _ | r' <;>
      simp only [fRegions, Transpose.Setting.regions, Transpose.Setting.constRegions, blT, blTables,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
        hb.rsp] at hb1 hb2 <;>
      obtain ⟨rfl, rfl⟩ := hb1 <;> obtain ⟨rfl, rfl⟩ := hb2
    all_goals first
      | exact absurd rfl hne
      | exact hDF
      | exact hDF.symm
      | exact hapF _ (by simp [blTables])
      | exact hDT _ (by simp [blTables])

omit h in
theorem fEnv_base0 {l w : Nat} (d : MachineData) : (fEnv c l w d).regions[0]? = some (rspOf d, 672) := rfl

omit h in
theorem fEnv_dst {l w : Nat} (d : MachineData) :
    (fEnv c l w d).regions[dstRegion]? = some (c.D l w, 512) := by
  simp [fEnv, fRegions, Tpl.env, Env.ofMachine, Transpose.Setting.regions,
    Transpose.Setting.constRegions, blT, blTables, dstRegion]

/-- The fix's start: the frame and the constants, the frame pointers, RAX the word, R12 the
destination's offset, RDI and RSI the buffer and its length. -/
structure FixOk (c : Call) (l w : Nat) (d : MachineData) : Prop where
  base : c.Base d
  hl : l < 25
  hw : w < 8
  rax : d.regs.get64 .rax = BitVec.ofNat 64 w
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 ((25 * c.mm + l) * 512)

/-- **The template describes the fix's start.** -/
theorem fEnv_match {l w : Nat} {d : MachineData} (hf : FixOk c l w d) : Match (fEnv c l w d) fS d := by
  have hfo := h.frameOk hf.base
  have hok : ∀ p ∈ ptrRegs, Transpose.SymOk p.2 = true := by decide
  have hb0 : (fT.env d (fRegions c l w d) (fVars c l w)).base 0 = rspOf d := rfl
  have hbs : ∀ {r : Nat} {t : Table}, blT.tables[r]? = some t →
      (fT.env d (fRegions c l w d) (fVars c l w)).base (r + 1) = tableAddr t := fun ht ↦
    Transpose.env_base_succ blT d (xs := [(c.D l w, 512)]) (vars := fVars c l w) ht
  refine Tpl.match_of (t := fT) (by simp [RegionsOk, fT, fRegions, Transpose.Setting.tpl,
      Transpose.Setting.regions, Transpose.Setting.constRegions, blT, blTables])
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun wr hw i hi ↦ ?_)
    (fun p hp ↦ by simp [fT, Transpose.Setting.tpl] at hp)
  · simp only [fT, Transpose.Setting.tpl, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | hp | hp
    · show rspOf d = (fT.env d (fRegions c l w d) (fVars c l w)).base 0 + BitVec.ofInt 64 0
      rw [hb0]; simp
    · rw [hf.base.ptrs p hp]
      simp only [ptrRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        (show c.F + _ = (fT.env d (fRegions c l w d) (fVars c l w)).base 0 + _
         rw [hb0, hf.base.rsp])
    · rcases hp with rfl | rfl | rfl | rfl
      · exact hf.rax
      · exact hf.r12
      · exact hf.base.rdi
      · exact hf.base.rsi
  · simp only [fT, Transpose.Setting.tpl, Transpose.Setting.labels, List.mem_map] at hp
    obtain ⟨⟨t, r⟩, hm, rfl⟩ := hp
    obtain ⟨hr, ht⟩ := Transpose.mem_zipIdx_one hm
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact hbs (by simpa using ht)
  · simp only [fT, Transpose.Setting.tpl, Transpose.Setting.bounds, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_filterMap] at hp
    rcases hp with (rfl | rfl) | ⟨⟨t, r⟩, hm, he⟩
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show (rspOf d).toNat % 16 = 0
      have := hfo.align; omega
    · exact align_bound (r := 0) (k := 5) (by decide) hfo.align
    · split at he
      · rename_i h32
        cases he
        obtain ⟨hr, ht⟩ := Transpose.mem_zipIdx_one hm
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at ht
        refine align_bound (r := r + 1) (k := 5) (by decide) ?_
        rw [hbs ht]
        have := (hfo.consts.tables t (List.mem_of_getElem? ht)).2.2
        rwa [h32] at this
      · cases he
  · simp only [fT, Transpose.Setting.tpl, List.mem_singleton] at hp
    subst hp
    show dstAddr.eval (fEnv c l w d) = (fEnv c l w d).base dstRegion + BitVec.ofInt 64 0
    rw [Env.base_eq (fEnv_dst d), BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [dstAddr, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
    show c.dst + (BitVec.ofNat 64 ((25 * c.mm + l) * 512) + BitVec.ofNat 64 w <<< 6) * BitVec.ofNat 64 8 =
      c.dst + BitVec.ofNat 64 (8 * ((25 * c.mm + l) * 512 + 64 * w + 0))
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    simp only [Nat.add_zero, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod]
    congr 1
    ring
  · simp only [fT, Transpose.Setting.tpl, List.nil_append] at hw
    simp only [Transpose.Setting.words, List.mem_flatMap] at hw
    obtain ⟨⟨t, r⟩, hm, hw⟩ := hw
    obtain ⟨hr, ht⟩ := Transpose.mem_zipIdx_one hm
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ht
    obtain ⟨k, rfl⟩ := Transpose.mem_tableWords hw
    show d.dmem.get? ((fT.env d (fRegions c l w d) (fVars c l w)).base (r + 1) +
        BitVec.ofNat 64 (8 * k + i)) =
      some (byteOf (BitVec.ofNat 64 (Nat.ofBytes (Transpose.chunk t.2.1 k))) i)
    rw [hbs ht, Transpose.byteOf_ofBytes (Transpose.chunk_length_le _ _) hi, Transpose.chunk_getElem hi]
    exact (hfo.consts.tables t (List.mem_of_getElem? ht)).1 _ _

/-- **A destination bit with a source** is the source's bit of the frame at the fix's start. -/
theorem dst_bit {l w : Nat} {d d' : MachineData} (hf : FixOk c l w d) (hm : Match (fEnv c l w d) wFix.S2 d')
    {z b o' b' : Nat} (hz : z < 64) (hb : b < 64) (hs : dstSrcOf wFix.S2 (8 * z) b = some (0, o', b'))
    (ho' : o' + 8 ≤ 672) :
    (word d'.dmem (c.D l w + BitVec.ofNat 64 (8 * z))).getLsbD b =
      (word d.dmem (rspOf d + BitVec.ofNat 64 o')).getLsbD b' := by
  have hwf := h.fEnv_wf hf.base hf.hl hf.hw
  rw [Transpose.word_of_loadInt (hm.loadSym_ro hwf (fEnv_dst d) (by omega) (by decide)).1,
    Transpose.word_of_loadInt ((h.fEnv_match hf).load_mem0_ro hwf (fEnv_base0 d) ho' (by decide)
      (fun _ _ _ ↦ rfl)).1]
  unfold dstSrcOf at hs
  split at hs
  · rename_i r o'' n c'' he
    split at hs
    · rename_i hrn
      subst hrn
      cases hs
      have hb' : bitIs (loadSym wFix.S2.mem dstRegion (8 * z) 8) b (.load 0 o' 8, b') = true := by
        unfold bitIs; rw [he]; exact beq_self_eq_true _
      rw [getLsbD_of_bitIs _ hb hb']
      rfl
    · cases hs
  · cases hs

/-- The destination's offset in words, as the bounds checks compute it. -/
theorem xS_eval {l w : Nat} {d : MachineData} (hl : l < 25) (hw : w < 8) :
    xS.eval (fEnv c l w d) = BitVec.ofNat 64 ((25 * c.mm + l) * 512 + 64 * w) := by
  obtain ⟨hlen, hlt⟩ := h.lane_lt hl
  simp only [xS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  show BitVec.ofNat 64 ((25 * c.mm + l) * 512) + BitVec.ofNat 64 w <<< 6 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show (25 * c.mm + l) * 512 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show w * 2 ^ 6 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (25 * c.mm + l) * 512 + 64 * w < 2 ^ 64 by omega)]
  omega

/-- **The first bounds check passes**: the slice holds the destination's start. -/
theorem fix_fail1 {l w : Nat} {d : MachineData} (hl : l < 25) (hw : w < 8) :
    (SBool.cmp .ult .W64 (.var 22) xS).eval (fEnv c l w d) = false := by
  obtain ⟨hlen, hlt⟩ := h.lane_lt hl
  show CmpOp.apply .ult .W64 (fVars c l w 22) (xS.eval (fEnv c l w d)) = false
  rw [h.xS_eval hl hw]
  show (BitVec.ofNat 64 c.len).ult (BitVec.ofNat 64 ((25 * c.mm + l) * 512 + 64 * w)) = false
  unfold BitVec.ult
  refine decide_eq_false fun hc ↦ ?_
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hc
  omega

/-- **The second bounds check passes**: the slice holds the destination's 64 words. -/
theorem fix_fail2 {l w : Nat} {d : MachineData} (hl : l < 25) (hw : w < 8) :
    (SBool.or (.cmp .ult .W64 restS (.lit 63)) (.cmp .eq .W64 restS (.lit 63))).eval (fEnv c l w d) =
      false := by
  obtain ⟨hlen, hlt⟩ := h.lane_lt hl
  have hr : restS.eval (fEnv c l w d) = BitVec.ofNat 64 (c.len - ((25 * c.mm + l) * 512 + 64 * w)) := by
    show fVars c l w 22 - xS.eval (fEnv c l w d) = _
    rw [h.xS_eval hl hw]
    simp only [fVars, show (22 : Nat) ≠ 18 by decide, show (22 : Nat) ≠ 20 by decide,
      show (22 : Nat) ≠ 21 by decide, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  show (CmpOp.apply .ult .W64 (restS.eval (fEnv c l w d)) (BitVec.ofNat 64 63) ||
    CmpOp.apply .eq .W64 (restS.eval (fEnv c l w d)) (BitVec.ofNat 64 63)) = false
  rw [hr]
  have hlt' : c.len - ((25 * c.mm + l) * 512 + 64 * w) < 2 ^ 64 := by omega
  show ((BitVec.ofNat 64 (c.len - ((25 * c.mm + l) * 512 + 64 * w))).ult (BitVec.ofNat 64 63) ||
    (BitVec.ofNat 64 (c.len - ((25 * c.mm + l) * 512 + 64 * w)) == BitVec.ofNat 64 63)) = false
  rw [ofNat_beq hlt' (by decide)]
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt', Bool.or_eq_false_iff]
  exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩

end Call.Ok

end

end ProverAsm.Witness.X64.BlockLanes

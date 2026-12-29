module

public import ProverX64V3Clmul.Shim.ProgramNew.Fin.Walk
public import ProverX64V3Clmul.Shim.ProgramNew.Fin.Restrict
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Model
public import ProverAsm.Heavy

/-!
# `Program::new`'s result (P5): `FinStep`

From `fin` the leaf `wFin` writes the slot's 216 bytes `bs` (`resV`'s words) and returns
(`At2.exit`). `ProgramNewPostTab`'s `.ok` branch:

- the runtime: `RtIn` across the leaf (`Err.RtIn.leaf`), memory changed only on the stack, in the
  slot and in `TABLES` (`Err.inLim_base`);
- `bs`: its first 128 bytes the compiled program's (`resV_load`), word `0` its instructions'
  capacity (below `2^63`, not the niche); the stacked bytecode's capacity, buffer and length,
  `bytecode.blocks`' and the IV's words (`resV`'s last eleven);
- the blocks `nbl` the function holds at `fin` (the stacked buffer and `bytecode.blocks`'), which
  the leaf does not write: the result read through `restrict` to `cbl ++ nbl` reads as `fin`'s
  memory (`blocksShape_restrict`, `bytecodeBlocks_restrict`, `wordsAt_restrict`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## Bytes and words -/

/-- A little-endian sum of digits is `Nat.ofBytes` of the digits. -/
theorem sum_digits (f : Nat → UInt8) :
    ∀ n, ((List.range n).map fun i ↦ (f i).toNat * 256 ^ i).sum = Nat.ofBytes ((List.range n).map f)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.map_singleton,
      List.map_singleton, List.sum_singleton, natOfBytes_append_single, sum_digits f n,
      List.length_map, List.length_range, Nat.mul_comm ((f n).toNat)]

/-- **A byte of a word of bytes**: byte `t` of the 8 bytes of `xs` from `o`. -/
theorem byteOf_bsWord {xs : List UInt8} {o t : Nat} (ho : o + 8 ≤ xs.length) (ht : t < 8) :
    byteOf (BitVec.ofNat 64 (bsWord xs o 8)) t = xs[o + t] := by
  have e : bsWord xs o 8 = Nat.ofBytes ((List.range 8).map fun i ↦ xs.getD (o + i) 0) :=
    sum_digits (fun i ↦ xs.getD (o + i) 0) 8
  have hlt : Nat.ofBytes ((List.range 8).map fun i ↦ xs.getD (o + i) 0) < 2 ^ 64 := by
    have := natOfBytes_lt ((List.range 8).map fun i ↦ xs.getD (o + i) 0)
    simpa using this
  have hot : o + t < xs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht o) ho
  rw [byteOf_mod, BitVec.toNat_ofNat, e, Nat.mod_eq_of_lt hlt,
    natOfBytes_div _ t (by simpa using ht)]
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hot, UInt8.ofNat_toNat]

/-- The 8 bytes from `o` of bytes in memory, as a word. -/
theorem wordOf_bsWord {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {o : Nat} (ho : o + 8 ≤ bs.length) : wordOf d (a + BitVec.ofNat 64 o) 8 = bsWord bs o 8 := by
  unfold wordOf bsWord
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hoi : o + i < bs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) ho
  rw [ProverAsm.Model.End.Repr.addr_add, h (o + i) hoi, Option.getD_some, List.getD_eq_getElem _ _ hoi]

/-- A `usize` of bytes in memory. -/
theorem bsWord_of_usize {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {o v : Nat} (ho : o + 8 ≤ bs.length) (hu : UsizeAt d (a + BitVec.ofNat 64 o) v) :
    bsWord bs o 8 = v := by
  rw [← wordOf_bsWord h ho]
  exact (ProverAsm.Bus.X64.wordAt_of_usizeAt hu).2

/-- A word of a list's first bytes. -/
theorem bsWord_take {xs : List UInt8} {o m : Nat} (h : o + 8 ≤ m) :
    bsWord (xs.take m) o 8 = bsWord xs o 8 := by
  unfold bsWord
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) h)]

/-! ## Arithmetic, apart from the proof's context -/

theorem toNat_lit {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sixteen_lt {n : Nat} (h : n < 2 ^ 57) : 16 * n < 2 ^ 61 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)

theorem nBlk_lt {n : Nat} (h : n < 2 ^ 57) : nBlk n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (sixteen_lt h) _) (by decide)))

theorem off27 {k : Nat} (hk : k < 27) : 8 * k + 8 ≤ 216 := by omega

theorem idx_hi (j : Nat) : (184 + j) / 8 = 23 + j / 8 ∧ (184 + j) % 8 = j % 8 := by
  omega

theorem idx_lo {j : Nat} (hj : j < 216) : j / 8 < 27 := by omega

theorem idx_iv {j : Nat} (hj : j < 32) : j / 8 < 4 ∧ 8 * (j / 8) + 8 ≤ 32 := by omega

/-- `digestBytes`' 32 bytes. -/
theorem digestBytes_length (h : LeanVM.Protocol.Digest256) :
    (LeanVM.Protocol.KeccakHash.digestBytes h).length = 32 := by
  simp [LeanVM.Protocol.KeccakHash.digestBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-! ## The step -/

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **W3, the result**: from `fin`, the slot written and the return, `ProgramNewPostTab`'s `.ok`. -/
theorem fin_step (hS : fsz ≤ S) : FinStep rt S := by
  intro r hr g st hA
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨hok, hn0, hn1, hal, h40, h36, h64, h66, hiv, hws, hshape, hrin⟩ := hA.p
  have h16 : 16 * r.prog.length < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (sixteen_lt hn1) (by decide)
  have h16' : 16 * r.prog.length < 2 ^ 63 :=
    Nat.lt_of_lt_of_le (sixteen_lt hn1) (by decide)
  have hnb := nBlk_lt hn1
  clear hn1
  refine At2.walk hp hA (cuts := []) (jt := []) wFin ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hpc', hrsp', hsv', hso'⟩ := At2.exit hA hm hpc exitFin
  -- the environment, the slot and the compiled program
  have hb1 : (fin.envAt r.k g st.data).regions[1]? = some (reg r.m0 .rdi, 216) := by
    rw [show reg r.m0 .rdi = g 5 from (hA.fixed.regs .rdi).symm]
    show (fin.regions g)[1]? = _
    rw [Cut.regions_get]
    rfl
  have hb2 : (fin.envAt r.k g st.data).regions[2]? = some (reg r.m0 .rsi, 128) := by
    rw [show reg r.m0 .rsi = g 4 from (hA.fixed.regs .rsi).symm]
    show (fin.regions g)[2]? = _
    rw [Cut.regions_get]
    rfl
  have hres : ∀ j < 216, st'.data.dmem.get? (reg r.m0 .rdi + BitVec.ofNat 64 j) =
      some (byteOf ((resV.getD (j / 8) (.lit 0)).eval (fin.envAt r.k g st.data)) (j % 8)) := by
    intro j hj
    have hk : j / 8 < 27 := idx_lo hj
    have := ProverAsm.Bus.X64.word_at hm hb1 (off := 8 * (j / 8)) (off27 hk) (fwFin (j / 8) hk)
      (j % 8) (Nat.mod_lt _ (by decide))
    rwa [ProverAsm.Model.End.Repr.addr_add, Nat.div_add_mod] at this
  let bs : List UInt8 := (List.range 216).map fun j ↦
    byteOf ((resV.getD (j / 8) (.lit 0)).eval (fin.envAt r.k g st.data)) (j % 8)
  have hbl : bs.length = 216 := by simp [bs]
  have hbs : BytesAt st'.data.dmem (reg r.m0 .rdi) bs := fun j hj => by
    rw [hres j (by rw [hbl] at hj; exact hj)]
    simp [bs]
  have hw : ∀ k < 27, bsWord bs (8 * k) 8 =
      ((resV.getD k (.lit 0)).eval (fin.envAt r.k g st.data)).toNat := fun k hk =>
    bsWord_of_usize hbs (by rw [hbl]; exact off27 hk)
      (ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at hm hb1 (off27 hk) (fwFin k hk)))
  have w128 : bsWord bs 128 8 = 16 * r.prog.length := by
    rw [show bsWord bs 128 8 = (g 36).toNat from hw 16 (by decide), h36, toNat_lit h16]
  have w136 : bsWord bs 136 8 = (g 31).toNat := hw 17 (by decide)
  have w144 : bsWord bs 144 8 = 16 * r.prog.length := by
    rw [show bsWord bs 144 8 = (g 40).toNat from hw 18 (by decide), h40, toNat_lit h16]
  have w152 : bsWord bs 152 8 = nBlk r.prog.length := by
    rw [show bsWord bs 152 8 = (g 64).toNat from hw 19 (by decide), h64, toNat_lit hnb]
  have w160 : bsWord bs 160 8 = (g 65).toNat := hw 20 (by decide)
  have w168 : bsWord bs 168 8 = nBlk r.prog.length := by
    rw [show bsWord bs 168 8 = (g 66).toNat from hw 21 (by decide), h66, toNat_lit hnb]
  have w176 : bsWord bs 176 8 = 16 * r.prog.length := by
    rw [show bsWord bs 176 8 = (g 40).toNat from hw 22 (by decide), h40, toNat_lit h16]
  -- the compiled program's bytes, as at the entry
  have h23 : g 23 = tablesRegion.1 :=
    base_ghost hA (r := 8) (l := gPowTablesLabel) rfl (by decide +kernel)
  have hcp : ∀ j < 128, st.data.dmem.get? (reg r.m0 .rsi + BitVec.ofNat 64 j) =
      r.m0.dmem.get? (reg r.m0 .rsi + BitVec.ofNat 64 j) := fun j hj => by
    refine mine_kept hpre hS hA (by decide) (cp_mine hpre hj) ?_
    rw [h23]
    exact (Err.obj_byte hpre (q := (reg r.m0 .rsi, 128)) (List.mem_cons_self ..) hj).2.2
  have hcl : r.cbs.length = 128 := hpre.2.2.2.2.1
  have hcb : BytesAt r.m0.dmem (reg r.m0 .rsi) r.cbs := hpre.2.2.2.2.2.1
  have hlow : ∀ j (h1 : j < 128) (h2 : j < bs.length), bs[j] = r.cbs[j]'(by rw [hcl]; exact h1) := by
    intro j h1 h2
    simp only [bs, List.getElem_map, List.getElem_range]
    rw [resV_load j h1]
    show byteOf ((fin.envAt r.k g st.data).load 2 (8 * (j / 8)) 8) (j % 8) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), Nat.div_add_mod, Env.base_eq hb2]
    show ((st.data.dmem.get? (reg r.m0 .rsi + BitVec.ofNat 64 j)).getD 0) = _
    rw [hcp j h1, hcb j (by rw [hcl]; exact h1), Option.getD_some]
  have htake : bs.take 124 = r.cbs.take 124 := by
    apply List.ext_getElem (by rw [List.length_take, List.length_take, hbl, hcl]; rfl)
    intro j h1 h2
    have hj : j < 124 := by
      rw [List.length_take, hbl] at h1; exact Nat.lt_of_lt_of_le h1 (Nat.min_le_left _ _)
    rw [List.getElem_take, List.getElem_take]
    exact hlow j (Nat.lt_trans hj (by decide)) (by rw [hbl]; exact Nat.lt_trans hj (by decide))
  -- the runtime at the return
  let nbl : List HeapBlock := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat (nBlk r.prog.length) ++ []
  have hrin' : RtIn True rt r.σ0 r.m0 nbl st'.data :=
    Err.RtIn.leaf hpre hS hA rfl hrin hm (by decide) wrFin
  obtain ⟨hdf', σ, hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := hrin'
  -- the leaf writes neither `cbl` nor `nbl`
  have hR : ∀ a, InLim (fin.envAt r.k g st.data) limF a →
      scratch r.m0 S a ∨ InRange (reg r.m0 .rdi) 216 a :=
    fun a h => Err.inLim_fs hpre hS hA rfl (by decide) h
  have hsw := hm.sameOutside_within hA.wf wrFin
  have hnwR : NoWrap (reg r.m0 .rdi) 216 := (hpre.2.2.2.2.2.2.2.2.2.2.1 (reg r.m0 .rdi, 216) (by simp)).2.1
  have hfr : ∀ a, (r.σ0.own a ∨ Unm r.m0 a) → ¬InLim (fin.envAt r.k g st.data) limF a :=
    fun a hf h => by
      rcases hR a h with h | h
      · obtain ⟨hm0, ho⟩ := stack_ok hpre (Err.scratch_ret hpre h)
        refine hf.elim ho fun hu => ?_
        unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at hm0
        cases hm0
      · unfold NoWrap at hnwR
        rw [inRange_iff hnwR] at h
        obtain ⟨j, hj, rfl⟩ := addr_of_range h.1 h.2
        have hmi := res_mine hpre hj
        exact hf.elim hmi.2.1 hmi.not_unm
  have hagree : ∀ b ∈ r.cbl ++ nbl, ∀ i < b.2,
      st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro b hb i hi
    refine hsw _ fun h => ?_
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hmine, hres', -⟩ := Err.obj_byte hpre (List.mem_cons_of_mem _ hb) hi
      exact (hR _ h).elim (fun h => hmine.2.2 (Err.scratch_ret hpre h)) hres'
    · exact hfr _ ((how.2 b hb).2.2 i hi) h
  have hrr : restrict st'.data.dmem (r.cbl ++ nbl) = restrict st.data.dmem (r.cbl ++ nbl) :=
    restrict_congr hagree
  have hlive : ∀ b ∈ r.cbl ++ nbl, b ∈ σ.live := fun b hb =>
    (List.mem_append.mp hb).elim (fun hb => hkl b (hpre.2.2.2.2.2.2.2.2.2.1 b hb))
      fun hb => (how.2 b hb).2.1
  have hsz : ∀ b ∈ r.cbl ++ nbl, b.2 < 2 ^ 64 := fun b hb =>
    Nat.lt_trans (hrt.2.1.1.2.2 b (hlive b hb)).2.2.2.1 (by decide)
  have hL : ∀ b ∈ bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat (nBlk r.prog.length),
      b ∈ r.cbl ++ nbl := fun b hb => by simp [nbl, hb]
  have hsb : (g 31, 128 * r.prog.length) ∈ r.cbl ++ nbl := by simp [nbl]
  have hbb : bytecodeBlocks (restrict st'.data.dmem (r.cbl ++ nbl)) (nBlk r.prog.length) (g 65).toNat
      (nBlk r.prog.length) = bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat
      (nBlk r.prog.length) := by
    rw [hrr]; exact bytecodeBlocks_restrict hsz hshape hL
  have hsz' : (stackedOf r.prog).size = 16 * r.prog.length := Iv.stackedOf_size r.prog
  have h31 : (g 31).toNat ≠ 0 := fun h =>
    (hrt.2.1.1.2.2 _ (hlive _ hsb)).2.2.1 (BitVec.eq_of_toNat_eq (by simpa using h))
  -- the result
  refine .done _ (.inl ⟨hpc', hrsp', ⟨σ, hdf', htab, htf.2.2, htf.2.1, hnf, ?_⟩, hhk⟩)
  rw [hok]
  refine ⟨⟨⟨rtPost_saved hsv' fun _ h => h, hrt.1, hrt.2.1.1, hso'.mono fun a h => ?_,
      fun p hp => (hrt.2.2 p hp).elim .inl fun h => .inr (.inl h), hrt.2.1.2⟩, hrt.2.2⟩,
    ?_, built_of_blocks htab (htf.1 trivial), bs, nbl, hbl, hbs, htake, ?_, ?_, how, hkl, hnl, hnt⟩
  · -- memory changed on the stack, in the slot and in `TABLES`
    rcases h with h | h | h | h
    · rcases Err.inLim_base hpre hS hA rfl rfl (by decide) h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr (.inr h))))
    · exact h.elim .inl fun h => .inr (.inr (.inr h))
    · exact (out_scratch hpre h).elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · -- word `0`: the instructions' capacity, below `2^63`
    have hcap : bsWord r.cbs 0 8 < 2 ^ 63 := hpre.2.2.2.2.2.2.2.1.2.1.2.1
    have hf : fieldOf st'.data.dmem (reg r.m0 .rdi) 0 = bsWord r.cbs 0 8 := by
      show wordOf _ (_ + BitVec.ofNat 64 0) 8 = _
      rw [wordOf_bsWord hbs (by rw [hbl]; decide), ← bsWord_take (m := 124) (by decide), htake,
        bsWord_take (by decide)]
    rw [hf]
    exact fun h => absurd (h ▸ hcap) (by decide)
  · -- the blocks
    rw [stackedBlocks, w128, w136, w152, w160, w168, hbb]
    have h16n : 16 * r.prog.length ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) hn0)
    simp only [vecBlock, h16n, ↓reduceIte, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, List.singleton_append, nbl, List.append_nil, show 8 * (16 * r.prog.length) = 128 * r.prog.length
        by rw [← Nat.mul_assoc]]
  · -- the stacked bytecode
    refine ⟨by rw [w144, hsz'], ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [w168, hsz', nBlk],
      by rw [w152, w160, w168, hrr]; exact blocksShape_restrict hsz hshape hL,
      by rw [w176, hsz'], ?_⟩
    · rw [w128, Array.length_toList, hsz']
    · rw [w128]; exact h16'
    · rw [w136]; exact h31
    · rw [w136]; exact hal
    · rw [w136, hrr]
      refine wordsAt_restrict hsz hws ?_
      rw [Array.length_toList, hsz', BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show 8 * (16 * r.prog.length) = 128 * r.prog.length by rw [← Nat.mul_assoc]]
      exact hsb
    · -- the IV
      show bs.drop 184 = ivBytes r.prog
      apply List.ext_getElem (by rw [List.length_drop, hbl, ivBytes, digestBytes_length])
      intro j h1 h2
      have hj : j < 32 := by rw [List.length_drop, hbl] at h1; exact Nat.lt_of_lt_of_le h1 (by decide)
      obtain ⟨e1, e2⟩ := idx_hi j
      obtain ⟨hj4, hj8⟩ := idx_iv hj
      have hiv_len : 8 * (j / 8) + 8 ≤ (ivBytes r.prog).length := by
        rw [ivBytes, digestBytes_length]; exact hj8
      rw [List.getElem_drop]
      simp only [bs, List.getElem_map, List.getElem_range]
      rw [e1, e2, resV_iv j hj]
      show byteOf (g (60 + j / 8)) (j % 8) = _
      rw [hiv (j / 8) hj4, byteOf_bsWord hiv_len (Nat.mod_lt _ (by decide))]
      simp only [Nat.div_add_mod]

end

end

#guard_axioms fin_step

end ProverX64V3Clmul.Shim.ProgramNew.Fin

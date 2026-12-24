module

public import ProverX64V3Clmul.Shim.Start.Insert.Table

/-!
# The hint map's `insert`: the return

`step163`: from the mirror's write (`c163`) the exit walk writes the mirror's byte, the header's
counts, the slot's bucket (the key, then the value's words from the frame) and `out`'s word, and
returns. What it leaves (`Left`) gives `insert`'s postcondition (`Facts.post`).

- `walk_cover`: the exit walk's writes, as numbers;
- `left_words`, `left_bytes`, `left_bucket`: the words, bytes and bucket it writes.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)

public section

/-! ## The exit walk's writes -/

theorem fw1 : ∀ j < 8, findWrite 1 j memX = some (.lit 18446744073709551615, j) := by
  decide +kernel

theorem fw2g : ∀ j < 8, findWrite 2 (16 + j) memX = some (.bin .sub .W64 (.load 2 16 8) (v 36), j) := by
  decide +kernel

theorem fw2i : ∀ j < 8,
    findWrite 2 (24 + j) memX = some (.bin .sub .W64 (.load 2 24 8) (.lit 18446744073709551615), j) := by
  decide +kernel

theorem fw5 : findWrite 5 0 memX = some (.un .trunc .W8 (v 26), 0) := by decide +kernel

theorem fw6k : ∀ j < 4, findWrite 6 j memX = some (.un .trunc .W32 (v 3), j) := by decide +kernel

/-- The bucket's bytes from 8: the frame's from 16. -/
theorem fw6v {o : Nat} (ho : o < 24) :
    ∃ X t, findWrite 6 (8 + o) memX = some (.load 0 X 8, t) ∧ X + t = 16 + o ∧ t < 8 := by
  interval_cases o <;> exact ⟨_, _, rfl, rfl, by decide⟩

theorem ones_eq : BitVec.ofNat 64 18446744073709551615 = -1#64 := by decide

theorem ones_word : (BitVec.ofNat 64 18446744073709551615).toNat % 256 ^ 8 = 2 ^ 64 - 1 := by
  decide

/-- A write's byte. -/
theorem memByte_of [Kraken.Labels] {env : Env} {r j : Nat} {b : BitVec 64} {v : Sym} {t : Nat}
    (h : findWrite r j memX = some (v, t)) : memByte env memX r b j = some (NativeRustcX64.Sym.byteOf (v.eval env) t) := by
  unfold memByte
  rw [h]

variable [Host] {k : Nat} {c : Ctx}

/-- The bytes the exit walk writes, as numbers: the frame, `out`'s word, the header's counts, the
mirror's byte, the slot's bucket. -/
def WalkN (c : Ctx) (i mp x : Nat) : Prop :=
  (c.fr.toNat ≤ x ∧ x < c.fr.toNat + 88) ∨ (c.out.toNat ≤ x ∧ x < c.out.toNat + 8) ∨
    (c.hdr.toNat + 16 ≤ x ∧ x < c.hdr.toNat + 32) ∨ x = c.ctrl.toNat + mp ∨
    (c.ctrl.toNat - 32 * (i + 1) ≤ x ∧ x < c.ctrl.toNat - 32 * i)

/-- **The exit walk's write ranges**, as numbers. -/
theorem walk_cover (he : Facts c) {env : Env} {i mp : Nat} (hi : i ≤ c.M) (hmp : mp < c.M + 17)
    (hr0 : env.regions[0]? = some (c.fr, 96)) (hr1 : env.regions[1]? = some (c.out, 24))
    (hr2 : env.regions[2]? = some (c.hdr, 48))
    (hr5 : env.regions[5]? = some (c.ctrl + BitVec.ofNat 64 mp, 1))
    (hr6 : env.regions[6]? = some (bucketAt c.ctrl 32 i, 32)) {a : BitVec 64}
    (h : ∃ q ∈ limX, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + q.2.2) : WalkN c i mp a.toNat := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -⟩ := he.lay
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  unfold WalkN
  simp only [limX, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at h1 h2
  · rw [hr0] at hb; cases hb; omega
  · rw [hr1] at hb; cases hb; omega
  · rw [hr2] at hb; cases hb; omega
  · rw [hr5] at hb; cases hb
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2; omega
  · rw [hr6] at hb; cases hb
    rw [he.bucket_toNat hi] at h1 h2; omega

/-- **The words the exit writes**: `out`'s all ones, the header's counts. -/
theorem left_words (he : Facts c) {env : Env} {d d' : DataMem} {i : Nat} (hm0 : env.mem0 = d) (hb2 : env.base 2 = c.hdr)
    (h36 : (env.vars 36).toNat = if c.t.ctrl i = ctrlEmpty then 1 else 0)
    (hhdr : ∀ o < 32, d.get? (c.hdr + BitVec.ofNat 64 o) = c.m0.dmem.get? (c.hdr + BitVec.ofNat 64 o))
    (hw1 : ∀ j < 8, d'.get? (c.out + BitVec.ofNat 64 j) = memByte env memX 1 c.out j)
    (hw2 : ∀ j < 48, d'.get? (c.hdr + BitVec.ofNat 64 j) = memByte env memX 2 c.hdr j) :
    WordAt d' c.out 8 (2 ^ 64 - 1) ∧
      WordAt d' (c.hdr + 16#64) 8 (c.t.setSlot i c.key c.v (h2 c.hs)).growth ∧
      WordAt d' (c.hdr + 24#64) 8 (c.t.items + 1) := by
  have hM58 := he.M_lt58
  have hgrow : c.t.growth < 2 ^ 58 := by
    have h1 := he.rep.growth
    have h2 := capOf_lt c.t.mask
    simp only [Ctx.M] at hM58
    omega
  have hitems : c.t.items < 2 ^ 58 := by
    have h1 := he.rep.growth
    have h2 := capOf_lt c.t.mask
    simp only [Ctx.M] at hM58
    omega
  have eG : (Sym.load 2 16 8).eval env = BitVec.ofNat 64 c.t.growth := load_word (by
    rw [hb2, hm0]
    exact he.tab.growth.of_agree fun j hj ↦ by rw [addr_add]; exact hhdr _ (by omega))
  have eI : (Sym.load 2 24 8).eval env = BitVec.ofNat 64 c.t.items := load_word (by
    rw [hb2, hm0]
    exact he.tab.items.of_agree fun j hj ↦ by rw [addr_add]; exact hhdr _ (by omega))
  have h36le : (env.vars 36).toNat ≤ c.t.growth := by
    rw [h36]; split
    · exact he.grow
    · exact Nat.zero_le _
  have hG : (BitVec.ofNat 64 c.t.growth).toNat = c.t.growth := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hgrow (by decide))
  have hIt : (BitVec.ofNat 64 c.t.items).toNat = c.t.items := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hitems (by decide))
  have xG : ((Sym.bin .sub .W64 (.load 2 16 8) (v 36)).eval env).toNat =
      (c.t.setSlot i c.key c.v (h2 c.hs)).growth := by
    show (BinOp.apply .sub .W64 ((Sym.load 2 16 8).eval env) (env.vars 36)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [eG, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hG]; exact h36le), hG, h36]
    show _ = if c.t.ctrl i = ctrlEmpty then c.t.growth - 1 else c.t.growth
    split <;> rfl
  have xI : ((Sym.bin .sub .W64 (.load 2 24 8) (.lit 18446744073709551615)).eval env).toNat =
      c.t.items + 1 := by
    show (BinOp.apply .sub .W64 ((Sym.load 2 24 8).eval env)
      (BitVec.ofNat 64 18446744073709551615)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [eI, ones_eq, BitVec.sub_neg, toNat_add_ofNat _ _ (by
      rw [hIt]; exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ hitems) (by decide)), hIt]
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have := wordAt_bytes (d := d') (a := c.out) (n := 8) fun j hj ↦ by
      rw [hw1 j hj, memByte_of (fw1 j hj)]
    rwa [show Sym.eval env (Sym.lit 18446744073709551615) = BitVec.ofNat 64 18446744073709551615
      from rfl, ones_word] at this
  · have := wordAt_bytes (d := d') (a := c.hdr + 16#64) (n := 8) fun j hj ↦ by
      rw [addr_add, hw2 (16 + j) (by omega), memByte_of (fw2g j hj)]
    rwa [xG, Nat.mod_eq_of_lt (by rw [h256, ← xG]; exact BitVec.isLt _)] at this
  · have := wordAt_bytes (d := d') (a := c.hdr + 24#64) (n := 8) fun j hj ↦ by
      rw [addr_add, hw2 (24 + j) (by omega), memByte_of (fw2i j hj)]
    rwa [xI, Nat.mod_eq_of_lt (by rw [h256, ← xI]; exact BitVec.isLt _)] at this

/-- **The slot's bucket**: the key, then the value's 24 bytes from the frame. -/
theorem left_bucket (he : Facts c) {env : Env} {d d' : DataMem} {i : Nat}
    (hm0 : env.mem0 = d) (hb0 : env.base 0 = c.fr) (h3 : env.vars 3 = reg c.m0 .rdx)
    (hframe : ∀ o < 24, d.get? (c.fr + BitVec.ofNat 64 (16 + o)) = valB c o)
    (hw6 : ∀ j < 32, d'.get? (bucketAt c.ctrl 32 i + BitVec.ofNat 64 j) =
      memByte env memX 6 (bucketAt c.ctrl 32 i) j) :
    hintE d' (bucketAt c.ctrl 32 i) c.key c.v := by
  have vVal : ∀ o < 24, d'.get? (bucketAt c.ctrl 32 i + BitVec.ofNat 64 (8 + o)) =
      c.m0.dmem.get? (c.val + BitVec.ofNat 64 o) := fun o ho ↦ by
    obtain ⟨X, t, hf, hXt, ht⟩ := fw6v ho
    rw [hw6 (8 + o) (by omega), memByte_of hf]
    show some (NativeRustcX64.Sym.byteOf (env.load 0 X 8) t) = _
    rw [byteOf_load ht le_rfl, hb0, hm0, hXt, hframe o ho]
    unfold valB
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (he.valM o ho)
    rw [hu]
    rfl
  have hfield : ∀ q < 3, fieldOf d' (bucketAt c.ctrl 32 i + 8#64) q = fieldOf c.m0.dmem c.val q :=
    fun q hq ↦ by
      unfold fieldOf wordOf
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      have ht' := List.mem_range.1 ht
      rw [addr_add, addr_add, addr_add, vVal (8 * q + t) (by omega)]
  refine ⟨?_, by rw [hfield 0 (by decide)]; exact he.v0, by rw [hfield 1 (by decide)]; exact he.v1,
    by rw [hfield 2 (by decide)]; exact he.v2⟩
  have hk := wordAt_bytes (d := d') (a := bucketAt c.ctrl 32 i) (n := 4)
    (x := (Sym.un .trunc .W32 (v 3)).eval env) fun j hj ↦ by
      rw [hw6 j (by omega), memByte_of (fw6k j hj)]
  unfold u32At
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hk.2]
  show (UnOp.apply .trunc .W32 (env.vars 3)).toNat % 256 ^ 4 = c.key.toNat
  rw [UnOp.apply, toNat_ext, toNat_low, h3, c.key_toNat]
  show _ % 2 ^ 32 % 256 ^ 4 = _
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 from rfl, Nat.mod_mod]

/-! ## The step -/

/-- **The return**: `insert`'s postcondition. -/
theorem step163 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c163 (P163 c) g st) : Goal k c 8 g st := by
  obtain ⟨⟨hdf, hso, h20, h21, h26, h31⟩, hfis, h36, h39, hslotB, hframe⟩ := hA.p
  generalize hid : (g 25).toNat = i at hfis h36
  have hg25 : g 25 = BitVec.ofNat 64 i := by rw [← hid, ofNat_toNat64]
  obtain ⟨hle, -, -⟩ := he.rep.findInsertSlot_spec hfis
  replace hle : i ≤ c.M := hle
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := he.lay
  have hmpl := mirrorPos_lt c.M i
  have hmpM := he.mirror_cases hle
  have hct : ∀ j ≤ c.M + 16, (c.ctrl + BitVec.ofNat 64 j).toNat = c.ctrl.toNat + j := fun j hj ↦
    toNat_add_ofNat _ _ (by omega)
  -- The regions of the cut.
  have hrb : ∀ r < 5, (c163.envAt k g st.data).regions[r]? = (baseRegs c)[r]? := fun r hr ↦
    base_regions cutOk163 hA.fixed (At2.g18 cutOk163 hA) hr
  have hb5 : (c163.envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64 (mirrorPos c.M i) := by
    have e := hA.m.aliases _ _ _
      (show c163.S.aliases.lookup (.bin .add .W64 (v 20) (v 39)) = some (5, -16) from rfl)
    have e' : g 20 + g 39 = (c163.envAt k g st.data).base 5 + BitVec.ofInt 64 (-16) := by
      refine Eq.trans ?_ e
      show _ = BinOp.apply .add .W64 (g 20) (g 39)
      simp only [BinOp.apply, low_W64, ext_W64]
    have e2 : (c163.envAt k g st.data).base 5 = g 20 + g 39 + 16#64 := by
      rw [e', BitVec.add_assoc, show BitVec.ofInt 64 (-16) + 16#64 = 0#64 from rfl, BitVec.add_zero]
    have h39n : (g 39).toNat + 16 = mirrorPos c.M i := by
      rw [h39, hg25, h21]; exact he.mirror hle
    rw [e2, h20, ← ofNat_toNat64 (g 39), BitVec.add_assoc, ← BitVec.ofNat_add, h39n]
  have hb6 : (c163.envAt k g st.data).base 6 = bucketAt c.ctrl 32 i := by
    have e := hA.m.aliases _ _ _
      (show c163.S.aliases.lookup (.bin .sub .W64 (v 20) slot32) = some (6, 32) from rfl)
    have e' : g 20 - (g 25 <<< 5) = (c163.envAt k g st.data).base 6 + BitVec.ofInt 64 32 := by
      refine Eq.trans ?_ e
      show _ = BinOp.apply .sub .W64 (g 20) (BinOp.apply .shl .W64 (g 25) (BitVec.ofNat 64 5))
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (by decide)]
    rw [show BitVec.ofInt 64 (32 : Int) = BitVec.ofNat 64 32 from rfl] at e'
    have hand : g 25 &&& BitVec.ofNat 64 c.M = g 25 :=
      BitVec.eq_of_toNat_eq (by rw [he.and_mask, hid]; exact he.and_le hle)
    have := he.bucket_sym (g 25)
    rw [hand, hid, he.and_le hle] at this
    rw [← this, ← h20, e', BitVec.add_sub_cancel]
  have hr5 : (c163.envAt k g st.data).regions[5]? =
      some (c.ctrl + BitVec.ofNat 64 (mirrorPos c.M i), 1) := by
    rw [← hb5]
    show (c163.regions g)[5]? = _
    rw [regions_some (show c163.rs[5]? = some (40, 1) from rfl)]
    rfl
  have hr6 : (c163.envAt k g st.data).regions[6]? = some (bucketAt c.ctrl 32 i, 32) := by
    rw [← hb6]
    show (c163.regions g)[6]? = _
    rw [regions_some (show c163.rs[6]? = some (41, 32) from rfl)]
    rfl
  -- The walk.
  refine At2.walk hp hA w163_eq ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hm' : Match (c163.envAt k g st.data) w163.S0 st'.data := hm
  obtain ⟨hpc', hrsp, hsaved, -⟩ := hA.exit hm hpc okX
  have hw : ∀ (r : Nat) (b : BitVec 64) (sz : Nat), (c163.envAt k g st.data).regions[r]? = some (b, sz) →
      ∀ j < sz, st'.data.dmem.get? (b + BitVec.ofNat 64 j) = memByte (c163.envAt k g st.data) memX r b j :=
    fun r b sz hr j hj ↦ by rw [hm'.mem r b sz hr j hj, w163_mem]
  have hwr : writesWithin w163.S0 limX = true := by
    have := okX
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hwalk : ∀ a : BitVec 64, ¬ WalkN c i (mirrorPos c.M i) a.toNat →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦
    hm'.sameOutside_within hA.wf hwr a fun h ↦ ha (walk_cover he hle hmpl (hrb 0 (by decide))
      (hrb 1 (by decide)) (hrb 2 (by decide)) hr5 hr6 h)
  have hgb' : ∀ a : BitVec 64, ¬ ((c.fr.toNat ≤ a.toNat ∧ a.toNat < c.fr.toNat + 88) ∨
      a.toNat = c.ctrl.toNat + i) → st.data.dmem.get? a = c.m0.dmem.get? a := fun a ha ↦
    hso a fun h ↦ ha (h.imp (he.frW_iff a).1 fun h ↦ by rw [h, hg25, hct i (by omega)])
  have hsame : ∀ a : BitVec 64, ¬ Wn c i (mirrorPos c.M i) a.toNat →
      st'.data.dmem.get? a = c.m0.dmem.get? a := fun a ha ↦ by
    unfold Wn at ha
    rw [hwalk a fun h ↦ ha (by
        unfold WalkN at h
        rcases h with h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))),
      hgb' a fun h ↦ ha (h.elim .inl fun h ↦ .inr (.inr (.inr (.inr (.inr h)))))]
  have vMir : st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 (mirrorPos c.M i)) = some (h2 c.hs) := by
    have := hw 5 _ 1 hr5 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, memByte_of fw5] at this
    rw [this, byte_h2' (by exact h26)]
  have vSlot : st'.data.dmem.get? (c.ctrl + BitVec.ofNat 64 i) = some (h2 c.hs) := by
    by_cases heq : i = mirrorPos c.M i
    · rw [heq] at ⊢; exact vMir
    · rw [hwalk _ (by unfold WalkN; rw [hct i (by omega)]; omega), ← hg25]
      exact hslotB
  obtain ⟨wOut, wG, wI⟩ := left_words he rfl (At2.base cutOk163 hA st.data (by decide)) h36
    (fun o ho ↦ hgb' _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
    (fun j hj ↦ hw 1 c.out 24 (hrb 1 (by decide)) j (by omega))
    (fun j hj ↦ hw 2 c.hdr 48 (hrb 2 (by decide)) j hj)
  have hB := left_bucket he (d := st.data.dmem) rfl (At2.base cutOk163 hA st.data (by decide))
    (hA.fixed.regs .rdx) hframe (fun j hj ↦ hw 6 _ 32 hr6 j hj)
  exact .done _ (.inl ⟨hpc', hrsp, he.post hfis hsaved (hm'.df.trans hdf)
    ⟨hsame, wOut, wG, wI, vMir, vSlot, hB⟩⟩)

end

end ProverX64V3Clmul.Shim.Start.Insert

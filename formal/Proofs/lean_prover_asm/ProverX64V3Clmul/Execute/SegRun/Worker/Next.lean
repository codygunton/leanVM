module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RunCut
public import ProverX64V3Clmul.Execute.SegRun.Worker.SegStep

/-!
# The segment worker (x86-64): the next segment

From `outW` (output `c` written, `Between` at `c + 1`): the next segment's head when `c + 1 < hi`
(`head0`, the bounds' window `8` bytes on, `σLoop`), else the return's cut (`outW_step`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

theorem gOf_lookup_none [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none)
    (env : Env) : gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]; rfl

/-- A byte of a range given by its bounds' numbers. -/
theorem inRange_of_toNat {b a : BitVec 64} {n : Nat} (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat < b.toNat + n) : InRange b n a := by
  unfold InRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  omega

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] in
/-- **The slot's region** at a cut whose alias `(slotAddr, 16, 0)` holds: segment `cc`'s slot. -/
theorem slot_ghost {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out H B P g st)
    (hal : B.aliases.lookup slotAddr = some (16, 0)) (h16 : B.rs[16]? = some (166, 584))
    {cc : Nat} (hg : Ghosts c g cc) : g 166 = SegRun.slot c.E.base cc := by
  have h := hA.m.aliases slotAddr 16 0 hal
  have hb : (B.envAt k g st.data).base 16 = g 166 :=
    Env.base_eq (show (B.regions g)[16]? = _ by rw [Cut.regions_get, h16]; rfl)
  rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  rw [← h]
  show g 38 + g 26 * BitVec.ofNat 64 584 = _
  rw [hg.base, hg.c26, BitVec.mul_comm, ← BitVec.ofNat_mul]
  rfl

omit [GPowTable T] [SharedGPowTable T] in
/-- **`outW`'s dirty ranges**: the frame's, the slot of segment `cc`. -/
theorem outW_dirty {g : Nat → BitVec 64} {cc : Nat}
    (hlo : c.lo ≤ cc) (hhi : cc < c.hi) (e : g 166 = SegRun.slot c.E.base cc) {d : MachineData}
    {a : BitVec 64} (h : InLim (outW.envAt k g d) outW.dirty a) :
    InLim (outW.envAt k g d) lim0 a ∨ c.H g a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [outW, ocut, List.zipIdx, List.map, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> dsimp only at h1 h2
  · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
  · change (outW.regions g)[16]? = _ at hb
    rw [Cut.regions_get] at hb
    cases hb
    dsimp only at h1 h2
    refine .inr (.inr (.inr ⟨cc, hlo, hhi, ?_⟩))
    rw [← e]
    show InRange _ 584 a
    exact inRange_of_toNat (by omega) (by omega)

omit [GPowTable T] [SharedGPowTable T] in
/-- `outW`'s test `c + 1 ≠ hi`. -/
theorem cond_next {E : Env} {cc : Nat} (h26 : E.vars 26 = BitVec.ofNat 64 cc)
    (h3 : E.vars Reg64.rdx.idx = reg c.m0 .rdx) (hcc : cc < c.hi) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var Reg64.rdx.idx))).eval E
      = b) : cc + 1 < c.hi ↔ b = true := by
  have hlt := (reg c.m0 .rdx).isLt
  have hhi : (reg c.m0 .rdx).toNat = c.hi := rfl
  have e : (BitVec.ofNat 64 cc + BitVec.ofNat 64 1 = reg c.m0 .rdx) ↔ cc + 1 = c.hi := by
    rw [← BitVec.ofNat_add, ← BitVec.toNat_inj, BitVec.toNat_ofNat, hhi,
      Nat.mod_eq_of_lt (by omega)]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h26, h3] at h
  subst h
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, e]
  omega

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- **The measure at the next segment's head** is below `outW`'s. -/
theorem μ_next {cc : Nat} (hcc : cc + 1 ≤ c.hi) {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h26 : (g 26).toNat = cc) (h26' : (g' 26).toNat = cc + 1) : μ c 1 g' d' < μ c 47 g d := by
  have e1 : μ c 1 g' d' = (c.hi - (cc + 1)) * 2 ^ 160 + 59 * 2 ^ 150 := by
    simp only [μ, h26', show ¬(1 = 0) from by decide, show ¬(finIdx ≤ 1) from by decide,
      ↓reduceIte, show phOf 1 = 59 * 2 ^ 150 from rfl, show inner 1 g' = 0 from rfl,
      Nat.add_zero]
  have e47 : μ c 47 g d = (c.hi - cc) * 2 ^ 160 + 13 * 2 ^ 150 := by
    simp only [μ, h26, show ¬(47 = 0) from by decide, show ¬(finIdx ≤ 47) from by decide,
      ↓reduceIte, show phOf 47 = 13 * 2 ^ 150 from rfl, show inner 47 g = 0 from rfl,
      Nat.add_zero]
  have e : (2 : Nat) ^ 160 = 1024 * 2 ^ 150 := by rw [show 160 = 10 + 150 from rfl, Nat.pow_add]
  have hP : 0 < (2 : Nat) ^ 150 := Nat.two_pow_pos _
  rw [e1, e47, e, show c.hi - cc = (c.hi - (cc + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
  generalize (2 : Nat) ^ 150 = P at hP ⊢
  generalize (c.hi - (cc + 1)) * (1024 * P) = Y
  omega

/-- **From `outW`**: the next segment's head when `c + 1 < hi`, else the return's cut. -/
theorem outW_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 47) outW (PoutW c) g st) : Goal k ρ c 47 g st := by
  obtain ⟨-, -, hokH, hcvH⟩ := ok_heads
  obtain ⟨-, -, hokF, hcvF, -⟩ := ok_fin
  obtain ⟨cc, σ', bl, hlo, hhi, hg, hb, hdf⟩ := hA.p
  have hlen : c.hi < c.bs.length := he.hi
  have h0 := region0 (B := outW) rfl hA
  set E := outW.envAt k g st.data with hE
  have e166 := slot_ghost hA (by decide) rfl hg
  have h3 : E.vars Reg64.rdx.idx = reg c.m0 .rdx := hA.fixed.regs .rdx
  have h26 : E.vars 26 = BitVec.ofNat 64 cc := hg.c26
  have hhi64 : c.hi < 2 ^ 64 := (reg c.m0 .rdx).isLt
  have hcc64 : cc < 2 ^ 64 := Nat.lt_trans hhi hhi64
  have hg26 : (g 26).toNat = cc := by rw [hg.c26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcc64]
  -- the leaf writes nothing
  have after : ∀ {st' : MachineState}, Match E wOutW.S0 st'.data →
      Between c (cc + 1) σ' bl st'.data := fun hm ↦
    hb.leaf he (by omega) (hm.kept_ro hA.wf) h0
      ((hm.sameOutside_within hA.wf (edgeOk2_within hokF)).mono fun a h ↦ by
        obtain ⟨q, hq, -⟩ := h; cases hq)
  have cov : ∀ {B : Cut2} {σ : List (Nat × Sym)} {j : Nat} {d : MachineData},
      lim0.all (covered σ [] outW B) = true → ∀ a, InLim E (outW.dirty ++ []) a ∨ heap c 47 g a →
      InLim (B.envAt k (gOf σ E) d) B.dirty a ∨ heap c j (gOf σ E) a := by
    intro B σ j d hcv a h
    rw [List.append_nil] at h
    rcases h with h | h
    · rcases outW_dirty hlo hhi e166 h with h | h
      · exact .inl (covered_all (fun _ _ ↦ rfl) hcv h)
      · exact .inr h
    · exact .inr h
  refine At2.walkE hρ.ok hp hA (hρ.cutM he hA rfl rfl (by decide) hg hhi fun r hr b n hbn t ht ↦ by
    have hr17 : r < 17 := by
      have := regions_lt (B := outW.toCut) hbn
      simpa [outW, ocut, entryRs, envRs] using this
    obtain rfl : r = 16 := by omega
    rw [show (outW.regions g)[16]? = some (g 166, 584) from rfl] at hbn
    cases hbn
    exact (hρ.own _ _ (.inl ⟨cc, hlo, hhi, slot_ghost hA (by decide) rfl hg ▸ inRange_of_lt _ ht⟩)).imp_right fun h _ ↦ h) wOutW ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `c + 1 < hi`: the next segment's head
    have hm : Match E wOutW.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + head0.i) := hpc
    have hlt : cc + 1 < c.hi := (cond_next h26 h3 hhi hc.1).mpr rfl
    have hb' := after hm
    have v : ∀ j, j ≠ 26 → j ≠ 25 → j ≠ 30 → j ≠ 31 → gOf σLoop E j = g j := fun j a b c d ↦ by
      rw [gOf_lookup_none (by simp [σLoop, a, b, c, d])]; rfl
    have b10 : E.base 10 = g 25 := Env.base_eq (show (outW.regions g)[10]? = _ from
      segRs_get10 (B := outW) rfl g)
    have bnd : ∀ j, j < c.bs.length → WordAt st.data.dmem
        (c.E.bp + BitVec.ofNat 64 (8 * j)) 8 (BitVec.ofNat 64 (c.bs.getD j 0)).toNat := fun j hj ↦ by
      have h := he.bounds j hj
      rw [getD_of_lt hj, toNat_of_word h]
      exact hb.word he (by omega) Call.bp_mem (by simp; omega) h
    have ld : ∀ j, j < c.bs.length → ∀ o, 8 * cc + o = 8 * j →
        E.load 10 o 8 = BitVec.ofNat 64 (c.bs.getD j 0) := fun j hj o ho ↦ by
      rw [load_of (a := c.E.bp + BitVec.ofNat 64 (8 * cc)) (by rw [b10, hg.bw])
        (by rw [addr_add, ho]; exact bnd j hj), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hg' : Ghosts c (gOf σLoop E) (cc + 1) :=
      { c26 := by
          show (Sym.bin .add .W64 (.var 26) (.lit 1)).eval E = _
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h26]
          exact (BitVec.ofNat_add _ _).symm
        mc := by rw [v 120 (by decide) (by decide) (by decide) (by decide), hg.mc]
        dc := by rw [v 23 (by decide) (by decide) (by decide) (by decide), hg.dc]
        pr := by rw [v 24 (by decide) (by decide) (by decide) (by decide), hg.pr]
        bw := by
          show (Sym.bin .add .W64 (.var 25) (.lit 8)).eval E = _
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          rw [show E.vars 25 = g 25 from rfl, hg.bw, BitVec.add_assoc, ← BitVec.ofNat_add,
            show 8 * cc + 8 = 8 * (cc + 1) by omega]
        op := by rw [v 27 (by decide) (by decide) (by decide) (by decide), hg.op]
        plo := by rw [v 33 (by decide) (by decide) (by decide) (by decide), hg.plo]
        sv := by rw [v 35 (by decide) (by decide) (by decide) (by decide), hg.sv]
        cv := by rw [v 36 (by decide) (by decide) (by decide) (by decide), hg.cv]
        bp := by rw [v 28 (by decide) (by decide) (by decide) (by decide), hg.bp]
        len := by rw [v 29 (by decide) (by decide) (by decide) (by decide), hg.len]
        pv := by rw [v 32 (by decide) (by decide) (by decide) (by decide), hg.pv]
        ga := by rw [v 34 (by decide) (by decide) (by decide) (by decide), hg.ga]
        pl := by rw [v 37 (by decide) (by decide) (by decide) (by decide), hg.pl]
        a := ld (cc + 1) (by omega) 8 (by omega)
        b := ld (cc + 2) (by omega) 16 (by omega)
        base := by rw [v 38 (by decide) (by decide) (by decide) (by decide), hg.base] }
    have h17 : gOf σLoop E 17 = c.fr.base := by
      rw [v 17 (by decide) (by decide) (by decide) (by decide)]; exact hA.fixed.base_eq
    have hB : At2 k c.m0 frameSize c.Out (heap c 1) head0 (Ph c) (gOf σLoop E) st' :=
      hA.next hm hpc hokH (fresh_head0 he hlt hb' hg' h17)
        (aliases_head hg' rfl fun _ ↦ rfl) (fun q hq ↦ by cases hq) (cov hcvH)
        ⟨cc + 1, σ', bl, by omega, hlt, hg', hb', hm.df.trans hdf⟩
    have h26' : (gOf σLoop E 26).toNat = cc + 1 := by
      rw [hg'.c26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (.inr ⟨1, _, head_of_head0 he hB, μ_next (by omega) hg26 h26'⟩)
  · -- `c + 1 = hi`: the return's cut
    have hm : Match E wOutW.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + fin.i) := hpc
    have heq : cc + 1 = c.hi := by
      have := (cond_next h26 h3 hhi hc.1).not.mpr (by decide)
      omega
    have hB : At2 k c.m0 frameSize c.Out (heap c finIdx) fin (Pfin c) (gOf [] E) st' :=
      hA.next hm hpc hokF (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
        (fun q hq ↦ by cases hq) (cov hcvF)
        ⟨σ', bl, by rw [Nat.max_eq_right (by omega), ← heq]; exact after hm, hm.df.trans hdf⟩
    refine .done _ (.inr ⟨finIdx, _, hB, ?_⟩)
    have e0 : μ c finIdx (gOf [] E) st'.data = 0 := by
      simp only [μ, show ¬(finIdx = 0) from by decide, le_refl, ↓reduceIte]
    rw [e0]
    have : 0 < (c.hi - cc) * 2 ^ 160 := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    simp only [μ, show ¬(47 = 0) from by decide, show ¬(finIdx ≤ 47) from by decide,
      ↓reduceIte, hg26]
    exact Nat.lt_of_lt_of_le this (Nat.le_add_right_of_le (Nat.le_add_right _ _))

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker

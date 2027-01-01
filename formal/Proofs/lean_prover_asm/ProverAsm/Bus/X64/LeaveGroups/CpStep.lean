module

public import ProverAsm.Bus.X64.LeaveGroups.CpRows

/-!
# `leave_groups`: a copy's step

From `cp` (`Inp.cp_step`): copy `j` of group `gi` writes its eight rows (`Inp.cp_after`); then the next copy
(`Inp.cp_more`) or, after the eighth, the group's end (`end_next`, `end_last`). The eight bound checks' panics are
unreachable: the rows `64 gi + j + 8 p` are below `64 n` (`cp_bound`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- A row index the copy checks is below `64 n`. -/
theorem cp_bound [Kraken.Labels] {E : Env} {gi j n c : Nat} (h51 : E.vars 51 = BitVec.ofNat 64 (64 * gi + j))
    (h29 : E.vars 29 = BitVec.ofNat 64 (64 * n)) (hgi : gi < n) (hj : j < 8) (hn : 64 * n < 2 ^ 64) (hc : c ≤ 56) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.var 51) (.lit c)) (.var 29)).eval E = true := by
  change CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.var 51) (.lit c)).eval E) (E.vars 29) = true
  rw [add_eval, show (Sym.var 51).eval E = E.vars 51 from rfl, show (Sym.lit c).eval E = BitVec.ofNat 64 c from rfl,
    h51, h29, ← BitVec.ofNat_add, ult_ofNat (by omega) hn]
  simp only [decide_eq_true_eq]
  omega

/-- The copy's first bound check passes: row `64 gi + j` is below `64 n`. -/
theorem cp_bound0 [Kraken.Labels] {E : Env} {gi j n : Nat} (h51 : E.vars 51 = BitVec.ofNat 64 (64 * gi + j))
    (h29 : E.vars 29 = BitVec.ofNat 64 (64 * n)) (hgi : gi < n) (hj : j < 8) (hn : 64 * n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.var 51) (.var 29)).eval E = true := by
  change CmpOp.apply .ult .W64 (E.vars 51) (E.vars 29) = true
  rw [h51, h29, ult_ofNat (by omega) hn]
  simp only [decide_eq_true_eq]
  omega

/-- The copy's last test: `192 + (184 + 192 j)` is `1720` exactly at `j = 7`. -/
theorem cp_test [Kraken.Labels] {E : Env} {j : Nat} (hj : j < 8) (h50 : E.vars 50 = BitVec.ofNat 64 (184 + 192 * j)) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 192) (.var 50)) (.lit 1720)).eval E = decide (j = 7) := by
  change CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.lit 192) (.var 50)).eval E) (BitVec.ofNat 64 1720) = _
  rw [add_eval, show (Sym.var 50).eval E = E.vars 50 from rfl, show (Sym.lit 192).eval E = BitVec.ofNat 64 192 from rfl,
    h50, ← BitVec.ofNat_add, eq_ofNat (by omega) (by decide)]
  by_cases h : j = 7 <;> simp [h]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

omit [Host] I in
/-- **A byte of a copy's ranges**: the frame's, or a byte of the block. -/
theorem cp_split {E : Env} {p : BitVec 64} (hB : NoWrap p (1536 * nG ly)) {c : Nat}
    (hb6 : E.regions[6]? = some (p + BitVec.ofNat 64 c, 1368)) (hc : c + 1368 ≤ 1536 * nG ly)
    {L : List (Nat × Nat × Nat)} (hL : ∀ q ∈ L, q = (0, 0, 256) ∨ (q.1 = 6 ∧ q.2.2 ≤ 1368)) {a : BitVec 64}
    (ha : InLim E L a) : InLim E [(0, 0, 256)] a ∨ ∃ i < 1536 * nG ly, a = p + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, x, sz, hx, h1, h2⟩ := ha
  rcases hL q hq with rfl | ⟨h6, hhi⟩
  · exact .inl ⟨_, List.mem_singleton_self _, x, sz, hx, h1, h2⟩
  · refine .inr ?_
    obtain ⟨r, lo, hi⟩ := q
    simp only at h6 hhi h1 h2
    subst h6
    rw [hb6, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    unfold NoWrap at hB
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    obtain ⟨i, hi', rfl⟩ := addr_of_range (b := p) (a := a) (n := 1536 * nG ly) (by omega) (by omega)
    exact ⟨i, hi', rfl⟩

/-- The copy's ranges' bytes: the stack's or the block's. -/
theorem Inp.cp_R (hS : 256 ≤ S) (hA : AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g st) {p : BitVec 64}
    (hB : NoWrap p (1536 * nG ly)) {c : Nat}
    (hb6 : (cp.envAt k g st.data).regions[6]? = some (p + BitVec.ofNat 64 c, 1368)) (hc : c + 1368 ≤ 1536 * nG ly)
    {a : BitVec 64} (ha : InLim (cp.envAt k g st.data) cpLim a) :
    scratchRet m0 S a ∨ ∃ i < 1536 * nG ly, a = p + BitVec.ofNat 64 i :=
  (cp_split hB hb6 hc (fun q hq ↦ (cpLim_mem hq).imp id fun ⟨p, hp, he⟩ ↦ by
    subst he; exact ⟨rfl, show 192 * p + 24 ≤ 1368 by omega⟩) ha).imp_left
    (I.frame_lim hS hA (by decide))

omit [Host] I in
/-- A range of the copy's dirty ranges or of its leaf's: the frame's, or region 6's first `1368` bytes. -/
theorem cpDirty_mem : ∀ q ∈ cp.dirty ++ cpLim, q = (0, 0, 256) ∨ (q.1 = 6 ∧ q.2.2 ≤ 1368) := by decide

omit [Host] I in
/-- The covering of a copy's ranges: the frame's stay dirty, region 6's are the block's. -/
theorem cp_cov {E : Env} {σ : RtState} {d : MachineData} {o : Nat}
    (hB : NewBlk σ0 m0 σ d (g 26) (1536 * nG ly)) (hb6 : E.regions[6]? = some (g 26 + BitVec.ofNat 64 o, 1368))
    (ho : o + 1368 ≤ 1536 * nG ly) {a : BitVec 64} (ha : InLim E (cp.dirty ++ cpLim) a) :
    InLim E [(0, 0, 256)] a ∨ Hp σ0 m0 g a :=
  (cp_split hB.2.1 hb6 ho cpDirty_mem ha).imp_right fun ⟨i, hi, he⟩ ↦ by subst he; exact (hB.2.2 i hi).1

/-- **The rows after a copy's leaf**: the old ones kept, row `64 gi + j + 8 p` for each lane `p`. -/
theorem Inp.cp_after (hS : 256 ≤ S) (hA : AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g st) {gi j : Nat}
    {grp : ProverAsm.Model.Gkr.Vertical.Group} (hG : InGroup rt σ0 m0 ly b gi g st.data) (hj : j < 8)
    (hgrp : ly.groups[gi]? = some (some grp))
    (hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false)
    (hrowsJ : ∀ j' < j, ∀ p < 8, RowAt ly st.data.dmem (g 26) (64 * gi + j' + 8 * p))
    (hb6 : (cp.envAt k g st.data).regions[6]? = some (g 26 + BitVec.ofNat 64 (1536 * gi + 24 * j), 1368))
    (hb7 : (cp.envAt k g st.data).regions[7]? = some (b.gp + BitVec.ofNat 64 (1536 * gi + 192 * j), 192))
    {Sy : SState} {st' : MachineState} (hm : Match (cp.envAt k g st.data) Sy st'.data)
    (hw : cpWords Sy = true) (hwi : writesWithin Sy cpLim = true) :
    RowsBelow ly st'.data.dmem (g 26) (64 * gi) ∧
      ∀ j' < j + 1, ∀ p < 8, RowAt ly st'.data.dmem (g 26) (64 * gi + j' + 8 * p) := by
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, hkept⟩, hgi, -, hrows⟩ := hG
  have hs := hm.sameOutside_within hA.wf hwi
  have hb0 : (cp.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
    rw [stdL_region_eq hA (by decide) (by decide)]; rfl
  have hBnw := hB.2.1
  unfold NoWrap at hBnw
  have keep : ∀ i, i < 64 * nG ly → (∀ q < 8, ∀ t < 24, ¬(1536 * gi + 24 * j + 192 * q ≤ 24 * i + t ∧
      24 * i + t < 1536 * gi + 24 * j + 192 * q + 24)) → RowAt ly st.data.dmem (g 26) i →
      RowAt ly st'.data.dmem (g 26) i := fun i hi hout hrow t ht ↦ by
    have h := hrow t ht
    rw [E_toBytes_length] at ht
    rw [addr_add] at h ⊢
    rw [← h]
    exact hs _ (I.cp_not_lim hS hB hb0 hb6 (by omega) (by omega) fun q hq ↦ hout q hq t ht)
  refine ⟨fun i hi ↦ keep i (by omega) (fun q _ t _ ↦ by omega) (hrows i hi), fun j' hj' p hp ↦ ?_⟩
  rcases Nat.lt_or_ge j' j with hlt | hge
  · exact keep _ (by omega) (fun q _ t _ ↦ by omega) (hrowsJ j' hlt p hp)
  · obtain rfl : j' = j := by omega
    exact I.cp_row hm hw hgi hj hgrp hcv hb6 hb7 hkept
      (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hp

/-- **The next copy.** -/
theorem Inp.cp_more (hS : 256 ≤ S) (hA : AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (cp.envAt k g st.data) wCp.S8 st'.data)
    (hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 192) (.var 50)) (.lit 1720))).eval
      (cp.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + cp.i)) :
    ∃ g', g' 27 = g 27 ∧ (g' 50).toNat = (g 50).toNat + 192 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, j, grp, hG, hj, hgrp, hcv, h50, h51, h52, h53, hrowsJ, hb6, hb7⟩ := cp_facts hA
  set E := cp.envAt k g st.data with hE
  have hj7 : j ≠ 7 := by
    have := hc
    change (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 192) (.var 50)) (.lit 1720)).eval E) = true at this
    rw [cp_test hj h50] at this
    simpa using this
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, -⟩, hgi, hl, -⟩ := id hG
  have hBnw := hB.2.1
  unfold NoWrap at hBnw
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf (edgeOk2_within cp_cp)
  obtain ⟨hrows', hrowsJ'⟩ := I.cp_after hS hA hG hj hgrp hcv hrowsJ hb6 hb7 hm cp_words8 (edgeOk2_within cp_cp)
  have h50' : gOf σCp2 E 50 = BitVec.ofNat 64 (184 + 192 * (j + 1)) := by
    show (Sym.bin .add .W64 (.lit 192) (.var 50)).eval E = _
    rw [add_eval, show (Sym.var 50).eval E = g 50 from rfl, h50,
      show (Sym.lit 192).eval E = BitVec.ofNat 64 192 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have h51' : gOf σCp2 E 51 = BitVec.ofNat 64 (64 * gi + (j + 1)) := by
    show (Sym.bin .add .W64 (.var 51) (.lit 1)).eval E = _
    rw [add_eval, show (Sym.var 51).eval E = g 51 from rfl, h51,
      show (Sym.lit 1).eval E = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rfl
  have h52' : gOf σCp2 E 52 = gOf σCp2 E 26 + BitVec.ofNat 64 (1536 * gi + 24 * (j + 1)) := by
    show (Sym.bin .sub .W64 (.ptr 6 1384) (.lit 1360)).eval E = g 26 + _
    rw [sub_eval, show (Sym.ptr 6 1384).eval E = E.base 6 + BitVec.ofInt 64 1384 from rfl, Env.base_eq hb6,
      show (Sym.lit 1360).eval E = BitVec.ofNat 64 1360 from rfl, BitVec.sub_eq_iff_eq_add,
      show BitVec.ofInt 64 1384 = BitVec.ofNat 64 1384 from rfl, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (g 26 + BitVec.ofNat 64 ·) (by omega)
  have h53' : gOf σCp2 E 53 = b.gp + BitVec.ofNat 64 (1536 * gi + 192 * (j + 1)) := by
    show (Sym.bin .add .W64 (.var 53) (.lit 192)).eval E = _
    rw [add_eval, show (Sym.var 53).eval E = g 53 from rfl, h53,
      show (Sym.lit 192).eval E = BitVec.ofNat 64 192 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (b.gp + BitVec.ofNat 64 ·) (by omega)
  have hfr := I.cp_fresh (g' := gOf σCp2 E) hS hgi (show j + 1 < 8 by omega) (hA.kept.trans hk) (hB.kept hk)
    (stdL_carry (g' := gOf σCp2 E) hA (by decide) (by decide) fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h52' h53'
  have hB' := I.base_write hG.1 hs hk (holeKept_of_match hm hA.wf rfl) hm.df (fun a ha ↦ I.cp_R hS hA hB.2.1 hb6 (by omega) ha)
    (g' := gOf σCp2 E) fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hP : PCp rt σ0 m0 ly b (gOf σCp2 E) st'.data :=
    ⟨gi, j + 1, grp, ⟨hB', hgi, hl, hrows'⟩, by omega, hgrp, hcv, h50', h51', h52', h53', hrowsJ'⟩
  refine ⟨gOf σCp2 (cp.envAt k g st.data), rfl, by
      rw [h50', h50, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega,
    hA.next (B := cp) hm hpc (σ := σCp2) (p := 6) (lim := cpLim) cp_cp hfr
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ (cp_cov hB hb6 (by omega) h).elim
      (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) h)) .inr) .inr)
    hP⟩
  simp only [cp, cut, List.mem_singleton] at hq
  subst hq
  show (Sym.bin .add .W64 (.var 31) (.var 50)).eval _ = _
  rw [add_eval, Env.base_eq (b := gOf σCp2 E 53) (n := 192) rfl, h53']
  show g 31 + gOf σCp2 E 50 = _
  rw [h50', hl.2.1, show BitVec.ofInt 64 184 = BitVec.ofNat 64 184 from rfl, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (b.gp + BitVec.ofNat 64 ·) (by omega)

/-- After the eighth copy: the group's rows written, the leaf's ranges and their covering. -/
theorem Inp.cp_done (hS : 256 ≤ S) (hA : AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (cp.envAt k g st.data) wCp.S9 st'.data)
    (hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 192) (.var 50)) (.lit 1720))).eval
      (cp.envAt k g st.data) = false) :
    ∃ gi, InGroup rt σ0 m0 ly b gi g st.data ∧ RowsBelow ly st'.data.dmem (g 26) (64 * (gi + 1)) ∧
      (∀ a, InLim (cp.envAt k g st.data) cpLim a → scratchRet m0 S a ∨
        ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i) ∧
      ∀ a, InLim (cp.envAt k g st.data) (cp.dirty ++ cpLim) a ∨ Hp σ0 m0 g a →
        InLim (cp.envAt k g st.data) [(0, 0, 256)] a ∨ Hp σ0 m0 g a := by
  obtain ⟨gi, j, grp, hG, hj, hgrp, hcv, h50, -, -, -, hrowsJ, hb6, hb7⟩ := cp_facts hA
  have hj7 : j = 7 := by
    have := hc
    change (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 192) (.var 50)) (.lit 1720)).eval _) = false at this
    rw [cp_test hj h50] at this
    simpa using this
  subst hj7
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, -⟩, hgi, -⟩ := id hG
  obtain ⟨hrows', hrowsJ'⟩ := I.cp_after hS hA hG hj hgrp hcv hrowsJ hb6 hb7 hm cp_words9 (edgeOk2_within cp_fr)
  refine ⟨gi, hG, fun i hi ↦ ?_, fun a ha ↦ I.cp_R hS hA hB.2.1 hb6 (by omega) ha,
    fun a h ↦ h.elim (cp_cov hB hb6 (by omega)) .inr⟩
  rcases Nat.lt_or_ge i (64 * gi) with hlt | hge
  · exact hrows' i hlt
  · have := hrowsJ' ((i - 64 * gi) % 8) (by omega) ((i - 64 * gi) / 8) (by omega)
    rwa [show 64 * gi + (i - 64 * gi) % 8 + 8 * ((i - 64 * gi) / 8) = i by omega] at this

/-- **A copy**: the next, the next group's head or the frees. The eight bound checks' panics are
unreachable (`cp_bound`). -/
theorem Inp.cp_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', g' 27 = g 27 ∧ (g' 50).toNat = (g 50).toNat + 192 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st') ∨
      (∃ g', AtL k S σ0 m0 fr (PFr rt σ0 m0 ly b) g' st') ∨ ∃ g', (g' 27).toNat = (g 27).toNat + 1 ∧ AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g' st') st := by
  obtain ⟨gi, j, -, ⟨⟨-, ⟨-, -, -, -, -, h29⟩, -⟩, hgi, -⟩, hj, -, -, -, h51, -⟩ := cp_facts hA
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hn : 64 * nG ly < 2 ^ 64 := by omega
  have pan : ∀ c ≤ 56,
      (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.var 51) (.lit c)) (.var 29))).eval (cp.envAt k g st.data) ≠ true :=
    fun c hc h ↦ by
      change (!(SBool.cmp .ult .W64 (.bin .add .W64 (.var 51) (.lit c)) (.var 29)).eval _) = true at h
      rw [cp_bound (E := cp.envAt k g st.data) h51 h29 hgi hj hn hc] at h
      cases h
  have pan0 : (SBool.not (.cmp .ult .W64 (.var 51) (.var 29))).eval (cp.envAt k g st.data) ≠ true := fun h ↦ by
    change (!(SBool.cmp .ult .W64 (.var 51) (.var 29)).eval _) = true at h
    rw [cp_bound0 (E := cp.envAt k g st.data) h51 h29 hgi hj hn] at h
    cases h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCp ⟨trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 pan0, fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (pan 8 (by decide)),
    fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (pan 16 (by decide)), fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (pan 24 (by decide)),
    fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (pan 32 (by decide)), fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (pan 40 (by decide)),
    fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (pan 48 (by decide)), fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 (pan 56 (by decide)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (I.cp_more hS hA hm hc.1 hpc)), fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨gi, hG, hrows, hR, hcv⟩ := I.cp_done hS hA hm hc.2.1
    exact .done _ (.inr (.inl (I.end_last hA hG hm hpc cp_fr hR (fun a h ↦ (hcv a h).imp_left
      fun h ↦ covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) h) hrows hc.1)))
  · obtain ⟨gi, hG, hrows, hR, hcv⟩ := I.cp_done hS hA hm hc.2.1
    exact .done _ (.inr (.inr (I.end_next hA hG hm hpc cp_h hR (fun a h ↦ (hcv a h).imp_left
      fun h ↦ covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) h) hrows hc.1)))

end

end

end ProverAsm.Bus.X64.LeaveGroups

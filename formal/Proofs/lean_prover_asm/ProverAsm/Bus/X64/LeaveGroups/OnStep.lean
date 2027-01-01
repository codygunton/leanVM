module

public import ProverAsm.Bus.X64.LeaveGroups.GroupEnd

/-!
# `leave_groups`: a covered group's identity rows

From `on` (`Inp.on_step`): four identity rows written (`Inp.on_rows`: the model's rows of a covered group are
`1`, `rowOf_eq`), then the next four (`Inp.on_more`), or, after the sixteenth time, the group's end
(`Inp.on_next`, `Inp.on_last`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- `F192::ONE`'s bytes: limb `0` is `1`. -/
theorem one_byte : ∀ t < 24,
    (1 : E).toBytes[t]? = some (byteOf (BitVec.ofNat 64 (if t / 8 = 0 then 1 else 0)) (t % 8)) := by
  decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

omit I in
/-- **Four identity rows**, written by a leaf at region 6 of `on`. -/
theorem on_rows {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) (hw : onWords Sy = true)
    {gi q : Nat} (hgi : gi < nG ly) (hq : q < 16)
    (hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = true)
    {p : BitVec 64} (hb6 : E.regions[6]? = some (p + BitVec.ofNat 64 (1536 * gi + 96 * q), 96)) {r : Nat}
    (hr : r < 4) : RowAt ly d.dmem p (64 * gi + 4 * q + r) := by
  have hrow : rowOf ly (64 * gi + 4 * q + r) = 1 := by
    have : gi < ly.groups.size := hgi
    rw [rowOf_eq ly (by omega), show (64 * gi + 4 * q + r) / 64 = gi by omega, hcv]
    simp
  unfold RowAt
  rw [hrow]
  intro t ht
  rw [E_toBytes_length] at ht
  have hw' := List.all_eq_true.mp (List.all_eq_true.mp hw r (List.mem_range.mpr hr)) (t / 8)
    (List.mem_range.mpr (by omega))
  have hb := bytes_at hm hb6 (off := 24 * r + 8 * (t / 8)) (w := 8) (by omega) (wrote_spec hw') (t % 8)
    (Nat.mod_lt _ (by decide))
  rw [addr_add, addr_add] at hb
  rw [← List.getElem?_eq_getElem, one_byte t ht, addr_add,
    show 24 * (64 * gi + 4 * q + r) + t = 1536 * gi + 96 * q + (24 * r + 8 * (t / 8) + t % 8) by omega, hb,
    lit_eval]

/-- The bytes an `on` leaf writes: the frame's or the block's. -/
theorem Inp.on_R (hS : 256 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtL k S σ0 m0 A P g st) (hstd : StdL A = true) {d : MachineData} {o : Nat}
    (hb6 : (A.envAt k g d).regions[6]? = some (g 26 + BitVec.ofNat 64 o, 96))
    (hB : NoWrap (g 26) (1536 * nG ly)) (ho : o + 96 ≤ 1536 * nG ly) {a : BitVec 64}
    (ha : InLim (A.envAt k g d) [(0, 0, 256), (6, 0, 96)] a) :
    scratchRet m0 S a ∨ ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i := by
  rcases inLim_two (x := (0, 0, 256)) (y := (6, 0, 96)) (by decide) ha with ha | ha
  · exact .inl (I.frame_lim hS hA hstd ha)
  · unfold NoWrap at hB
    have hnw : NoWrap (g 26 + BitVec.ofNat 64 o) 96 := by
      unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have h' := inLim_single hb6 hnw ha
    rw [inRange_iff hnw] at h'
    obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
    exact .inr ⟨o + i, by omega, addr_add _ _ _⟩

omit I in
/-- What `on` knows: the group, its four rows' region. -/
theorem on_facts (hA : AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g st) :
    ∃ gi q, InGroup rt σ0 m0 ly b gi g st.data ∧ q < 16 ∧
      ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = true ∧
      g 54 = BitVec.ofNat 64 (96 * q) ∧ g 55 = g 34 + BitVec.ofNat 64 (96 * q) ∧
      RowsBelow ly st.data.dmem (g 26) (64 * gi + 4 * q) ∧
      (on.envAt k g st.data).regions[6]? = some (g 26 + BitVec.ofNat 64 (1536 * gi + 96 * q), 96) := by
  obtain ⟨gi, q, hG, hq, hcv, h54, h55, hrows⟩ := hA.p
  refine ⟨gi, q, hG, hq, hcv, h54, h55, hrows, ?_⟩
  show some (g 55, 96) = _
  rw [h55, hG.2.2.1.2.2.2.2, addr_add]

/-- **The rows after an `on` leaf**: the old ones kept, four more. -/
theorem Inp.on_after (hS : 256 ≤ S) (hA : AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g st) {gi q : Nat}
    (hG : InGroup rt σ0 m0 ly b gi g st.data) (hq : q < 16)
    (hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = true)
    (hrows : RowsBelow ly st.data.dmem (g 26) (64 * gi + 4 * q))
    (hb6 : (on.envAt k g st.data).regions[6]? = some (g 26 + BitVec.ofNat 64 (1536 * gi + 96 * q), 96))
    {Sy : SState} {st' : MachineState} (hm : Match (on.envAt k g st.data) Sy st'.data)
    (hw : onWords Sy = true) (hwi : writesWithin Sy [(0, 0, 256), (6, 0, 96)] = true) :
    RowsBelow ly st'.data.dmem (g 26) (64 * gi + 4 * (q + 1)) := by
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, -⟩, hgi, -⟩ := hG
  have hs := hm.sameOutside_within hA.wf hwi
  have hb0 : (on.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
    rw [stdL_region_eq hA (by decide) (by decide)]; rfl
  intro i hi
  rcases Nat.lt_or_ge i (64 * gi + 4 * q) with hlt | hge
  · intro t ht
    have hrow := hrows i hlt t ht
    rw [E_toBytes_length] at ht
    rw [addr_add] at hrow ⊢
    rw [← hrow]
    exact hs _ (I.blk_not_lim hS hB hb0 hb6 (by have : gi < ly.groups.size := hgi; omega)
      (by have : gi < ly.groups.size := hgi; omega) (.inl (by omega)))
  · obtain ⟨r, hr, rfl⟩ : ∃ r < 4, i = 64 * gi + 4 * q + r := ⟨i - (64 * gi + 4 * q), by omega, by omega⟩
    exact on_rows hm hw hgi hq hcv hb6 hr

omit [Host] I in
/-- A byte of region 6's first `hi` bytes, at `p + o`, is a byte of the block at `p`. -/
theorem reg6_blk {E : Env} {p : BitVec 64} {N o n hi : Nat} (hB : NoWrap p N)
    (hb6 : E.regions[6]? = some (p + BitVec.ofNat 64 o, n)) (ho : o + hi ≤ N) (hhi : 0 < hi) {a : BitVec 64}
    (ha : InLim E [(6, 0, hi)] a) : ∃ i < N, a = p + BitVec.ofNat 64 i := by
  unfold NoWrap at hB
  have hnw : NoWrap (p + BitVec.ofNat 64 o) hi := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have h' := inLim_single hb6 hnw ha
  rw [inRange_iff hnw] at h'
  obtain ⟨i, hi', rfl⟩ := addr_of_range h'.1 h'.2
  exact ⟨o + i, by omega, addr_add _ _ _⟩

omit [Host] I in
/-- The covering of an `on` leaf's ranges: the frame's stay dirty, region 6's are the block's. -/
theorem on_cov {E : Env} {σ : RtState} {d : MachineData} {N o : Nat} (hB : NewBlk σ0 m0 σ d (g 26) N)
    (hb6 : E.regions[6]? = some (g 26 + BitVec.ofNat 64 o, 96)) (ho : o + 96 ≤ N) {a : BitVec 64}
    (ha : InLim E (on.dirty ++ [(0, 0, 256), (6, 0, 96)]) a) : InLim E [(0, 0, 256)] a ∨ Hp σ0 m0 g a := by
  rcases inLim_two (x := (0, 0, 256)) (y := (6, 0, 96)) (by decide) ha with ha | ha
  · exact .inl ha
  · obtain ⟨i, hi, rfl⟩ := reg6_blk hB.2.1 hb6 ho (by decide) ha
    exact .inr (hB.2.2 i hi).1

omit I in
/-- The regions every cut has, carried from a cut to one with the same frame. -/
theorem stdL_carry {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
    (hA : AtL k S σ0 m0 A P g st) (hsA : StdL A = true) (hsB : StdL B = true)
    (hg : ∀ j, j ∈ [5, 17, 18, 19, 20, 21] → g' j = g j) :
    ∀ r < 6, (B.regions g')[r]? = (baseRegs m0)[r]? := fun r hr ↦ by
  have := stdL_region_eq hA hsA (d := st.data) hr
  rw [stdL_region hsA hr] at this
  rw [Cut.regions_get, stdL_rs hsB hr, ← this]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  · simp [baseRs, hg 17 (by simp)]
  · simp [baseRs, hg 5 (by simp)]
  · simp [baseRs, hg 18 (by simp)]
  · simp [baseRs, hg 19 (by simp)]
  · simp [baseRs, hg 20 (by simp)]
  · simp [baseRs, hg 21 (by simp)]

omit I in
/-- The `on` test: `96 (q + 1)` is the group's `1536` bytes. -/
theorem on_test {E : Env} {q : Nat} (hq : q < 16) (h54 : E.vars 54 = BitVec.ofNat 64 (96 * q)) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.var 54)) (.lit 1536)).eval E = decide (q = 15) := by
  change CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.lit 96) (.var 54)).eval E) (BitVec.ofNat 64 1536) = _
  rw [add_eval, show (Sym.lit 96).eval E = BitVec.ofNat 64 96 from rfl, show (Sym.var 54).eval E = E.vars 54 from rfl,
    h54, ← BitVec.ofNat_add, eq_ofNat (by omega) (by decide)]
  by_cases h : q = 15 <;> simp [h]
  omega

/-- **The next four rows.** -/
theorem Inp.on_more (hS : 256 ≤ S) (hA : AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (on.envAt k g st.data) wOn.S0 st'.data)
    (hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.var 54)) (.lit 1536))).eval
      (on.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + on.i)) :
    ∃ g', g' 27 = g 27 ∧ (g' 54).toNat = (g 54).toNat + 96 ∧ AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, q, hG, hq, hcv, h54, h55, hrows, hb6⟩ := on_facts hA
  set E := on.envAt k g st.data with hE
  have hq15 : q ≠ 15 := by
    have := hc
    change (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.var 54)) (.lit 1536)).eval E) = true at this
    rw [on_test hq h54] at this
    simpa using this
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, -⟩, hgi, hl, -⟩ := id hG
  have hgi' : gi < ly.groups.size := hgi
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf (edgeOk2_within on_on)
  have h34 : g 34 = g 26 + BitVec.ofNat 64 (1536 * gi) := hl.2.2.2.2
  have h54' : gOf σOn2 E 54 = BitVec.ofNat 64 (96 * (q + 1)) := by
    show (Sym.bin .add .W64 (.lit 96) (.var 54)).eval E = _
    rw [add_eval, show (Sym.var 54).eval E = g 54 from rfl, h54,
      show (Sym.lit 96).eval E = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have h55' : gOf σOn2 E 55 = g 34 + BitVec.ofNat 64 (96 * (q + 1)) := by
    show (Sym.bin .add .W64 (.var 55) (.lit 96)).eval E = _
    rw [add_eval, show (Sym.var 55).eval E = g 55 from rfl, h55,
      show (Sym.lit 96).eval E = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have h6' : (on.regions (gOf σOn2 E))[6]? = some (gOf σOn2 E 26 + BitVec.ofNat 64 (1536 * gi + 96 * (q + 1)), 96) := by
    show some (gOf σOn2 E 55, 96) = _
    rw [h55', h34, addr_add]
    rfl
  have hrows' := I.on_after hS hA hG hq hcv hrows hb6 hm on_words0 (edgeOk2_within on_on)
  refine ⟨gOf σOn2 (on.envAt k g st.data), rfl, by
      rw [h54', h54, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega,
    hA.next (B := on) hm hpc (σ := σOn2) (p := 6) (lim := [(0, 0, 256), (6, 0, 96)]) on_on
    (I.rows_fresh hS (o := 1536 * gi + 96 * (q + 1)) (n := 96) (by omega) (by decide) (hB.kept hk) rfl
      (by decide) (stdL_carry hA (by decide) (by decide) fun j hj ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) h6')
    (fun x hx ↦ ?_) (fun x hx ↦ by cases hx)
    (fun a h ↦ h.elim (fun h ↦ (on_cov hB hb6 (by omega) h).elim
      (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) h)) .inr) .inr)
    ⟨gi, q + 1, ⟨I.base_write hG.1 hs hk (holeKept_of_match hm hA.wf rfl) hm.df (fun a ha ↦ I.on_R hS hA (by decide) hb6 hB.2.1 (by omega) ha)
        fun j hj ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, hgi, hl,
        fun i hi ↦ hrows' i (by omega)⟩, by omega, hcv, h54', h55', hrows'⟩⟩
  simp only [on, cut, List.mem_singleton] at hx
  subst hx
  show (Sym.bin .add .W64 (.var 34) (.var 54)).eval _ = _
  rw [add_eval, Env.base_eq (b := gOf σOn2 E 55) (n := 96) rfl, h55']
  show g 34 + gOf σOn2 E 54 = _
  rw [h54']
  exact (BitVec.add_zero _).symm

/-- The rows after the sixteenth `on` leaf: the group's. -/
theorem Inp.on_done (hS : 256 ≤ S) (hA : AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (on.envAt k g st.data) wOn.S1 st'.data)
    (hc : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.var 54)) (.lit 1536))).eval
      (on.envAt k g st.data) = false) :
    ∃ gi, InGroup rt σ0 m0 ly b gi g st.data ∧ RowsBelow ly st'.data.dmem (g 26) (64 * (gi + 1)) ∧
      (∀ a, InLim (on.envAt k g st.data) [(0, 0, 256), (6, 0, 96)] a → scratchRet m0 S a ∨
        ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i) ∧
      ∀ a, InLim (on.envAt k g st.data) (on.dirty ++ [(0, 0, 256), (6, 0, 96)]) a ∨ Hp σ0 m0 g a →
        InLim (on.envAt k g st.data) [(0, 0, 256)] a ∨ Hp σ0 m0 g a := by
  obtain ⟨gi, q, hG, hq, hcv, h54, -, hrows, hb6⟩ := on_facts hA
  have hq15 : q = 15 := by
    have := hc
    change (!(SBool.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.var 54)) (.lit 1536)).eval _) = false at this
    rw [on_test hq h54] at this
    simpa using this
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, -⟩, hgi, -⟩ := id hG
  have hgi' : gi < ly.groups.size := hgi
  subst hq15
  refine ⟨gi, hG, ?_, fun a ha ↦ I.on_R hS hA (by decide) hb6 hB.2.1 (by omega) ha,
    fun a h ↦ h.elim (on_cov hB hb6 (by omega)) .inr⟩
  have := I.on_after hS hA hG hq hcv hrows hb6 hm on_words1 (edgeOk2_within on_h)
  rwa [show 64 * gi + 4 * (15 + 1) = 64 * (gi + 1) by omega] at this

/-- **A covered group's identity rows.** -/
theorem Inp.on_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', g' 27 = g 27 ∧ (g' 54).toNat = (g 54).toNat + 96 ∧ AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g' st') ∨
      (∃ g', AtL k S σ0 m0 fr (PFr rt σ0 m0 ly b) g' st') ∨ ∃ g', (g' 27).toNat = (g 27).toNat + 1 ∧ AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOn ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (I.on_more hS hA hm hc.1 hpc)),
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · obtain ⟨gi, hG, hrows, hR, hcv⟩ := I.on_done hS hA hm hc.2.1
    exact .done _ (.inr (.inl (I.end_last hA hG hm hpc on_fr hR (fun a h ↦ (hcv a h).imp_left
      fun h ↦ covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) h) hrows hc.1)))
  · obtain ⟨gi, hG, hrows, hR, hcv⟩ := I.on_done hS hA hm hc.2.1
    exact .done _ (.inr (.inr (I.end_next hA hG hm hpc on_h hR (fun a h ↦ (hcv a h).imp_left
      fun h ↦ covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) h) hrows hc.1)))

end

end

end ProverAsm.Bus.X64.LeaveGroups

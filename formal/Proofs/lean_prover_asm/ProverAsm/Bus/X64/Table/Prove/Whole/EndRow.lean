module

public import ProverAsm.Bus.X64.Table.Prove.Whole.Run
public import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Bus.X64.Table.Prove.Whole.EndRun
import ProverAsm.Bus.X64.Table.Prove.Whole.AtRound
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Heavy

/-!
# What C8.10 says of the return

`end_row`: at the return, the transcript is the whole sumcheck's, the result has the six tables' claims, each in blocks of its own, and the inputs are as they were.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode TableBack TableClaimsHeld Named proofFree claimsFree vecsFree Back)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree arrayFree ptrOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

public section
variable [Host] {c : TCall} {σ' : RtState} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {st : MachineState}

/-- **The inputs at the return** are as they were. -/
theorem inputs_back (he : Entry c) (H : HomeC c) {own : List (BitVec 64 × Nat)} (hb : Back c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (c.a.written c.m0) c.m0 σ' own st) :
    ∀ i < 6, TableInputAt st.data.dmem (off (reg c.m0 .rsi) (tableInputBytes * i)) (c.a.bufs.getD i default) (c.a.ts.getD i default) := fun i hi ↦ by
  have hb6 : c.a.bufs.length = 6 := he.pre.2.2.2.2.2.2.1
  have ht : c.a.ts.length = 6 := he.pre.2.2.2.2.2.1
  have same : ∀ {x : BitVec 64 × Nat}, x ∈ inputs c → Same c.m0.dmem st.data.dmem x.1 x.2 := fun {x} hx ↦ Same.of_range fun q hq ↦ by
    have hx := List.mem_append_left consts hx
    obtain ⟨h1, h2, h3, h4⟩ := he.ro.free q ⟨x, hx, hq⟩
    have hm := mapped_in (he.ro.map x hx) hq
    have hs : ¬ scratchRet c.m0 c.S q := fun hy ↦ by
      have hw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
        unfold NoWrap
        have := H.rsp
        rw [H.sub le_rfl]
        omega
      exact not_both_of_apart (he.ro.off x hx).2 (he.ro.off x hx).1 hw hq hy
    have hsc : ¬ InRegions (c.sc.regions c.T) q := fun ⟨r, hr, hin⟩ ↦ h2 ⟨r, List.mem_append_left _ hr, hin⟩
    refine hb.mem q fun hx ↦ ?_
    rcases hx with (hx | hx | hx | (hx | ⟨h9, hx⟩) | (⟨i, hi, hx | hx⟩ | hx | hx)) | hx | hx
    · exact hs (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact h1 hx
    · rw [Option.isNone_iff_eq_none] at hx; rw [hx] at hm; cases hm
    · exact h3.1 hx
    · exact h3.2 h9 hx
    · exact hsc (cell_region hi hx)
    · exact hsc (line_region hi hx)
    · exact h1 hx
    · rw [Option.isNone_iff_eq_none] at hx; rw [hx] at hm; cases hm
    · exact h4 (task_byte hx)
    · obtain ⟨r, hr, hin⟩ := hx
      exact h2 ⟨r, List.mem_append_right _ ((List.mem_append.mp (ownWrites_perm.mem_iff.mpr hr)).elim (fun h ↦ List.mem_append_left _ h) fun h ↦ List.mem_append_right _ h), hin⟩
  refine input_keep (he.pre.2.2.2.2.2.2.2.1 i hi) ((same (x := (reg c.m0 .rsi, 6 * tableInputBytes)) (.head _)).part _ _ (by simp only [tableInputBytes]; omega)) fun x hx ↦ same ?_
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c.a.bufs.getD i default, c.a.ts.getD i default), ?_, hx⟩)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hz : i < (c.a.bufs.zip c.a.ts).length := by rw [List.length_zip]; omega
  rw [← List.getElem_zip (h := hz)]
  exact List.getElem_mem _

omit [Host] in
theorem usize_eq {dm : DataMem} {a : BitVec 64} {x y : Nat} (h : UsizeAt dm a x) (h' : UsizeAt dm a y) : x = y := (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h').2

omit [Host] in
/-- A claim's buffer is held. -/
theorem held_buf {dm : DataMem} {a : BitVec 64} {v : BitVec 64 × Nat} {n : Nat} {own : List (BitVec 64 × Nat)} (h : BufAt dm a v n) (hm : 0 < 24 * v.2 → (v.1, 24 * v.2) ∈ own) : ProverAsm.Contract.Prove.Cut.Held own v.1 (24 * n) := by
  obtain ⟨⟨cap, h1, -, -, h4, -⟩, h5⟩ := h
  obtain rfl := usize_eq h1 h5
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact .inl rfl
  · exact .inr ⟨_, hm (by omega), rfl, Nat.mul_le_mul_left _ h4⟩

omit [Host] in
/-- What the drop of a `Vec` frees, from its words. -/
theorem vecFree_eq {dm : DataMem} {a p : BitVec 64} {cap : Nat} (h0 : WordAt dm a 8 cap) (h1 : WordAt dm (a + BitVec.ofNat 64 8) 8 p.toNat) : vecFree dm a = if cap = 0 then [] else [p] := by
  have e0 : fieldOf dm a 0 = cap := by
    show wordOf dm (a + BitVec.ofNat 64 (8 * 0)) 8 = _
    rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero _]
    exact h0.2
  have e1 : ptrOf dm a 1 = p := by
    show BitVec.ofNat 64 (wordOf dm (a + BitVec.ofNat 64 (8 * 1)) 8) = _
    rw [show 8 * 1 = 8 from rfl, h1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold vecFree
  rw [e0, e1]

omit [Host] in
theorem free_names : ∀ cb : List ClaimBufs, ((cb.flatMap fun b ↦ [(b.1.1, 24 * b.1.2), (b.2.1, 24 * b.2.2)]).filter fun r ↦ 0 < r.2).map (·.1) =
    cb.flatMap fun b ↦ (if b.1.2 = 0 then [] else [b.1.1]) ++ if b.2.2 = 0 then [] else [b.2.1]
  | [] => rfl
  | b :: cb => by
    rw [List.flatMap_cons, List.filter_append, List.map_append, free_names cb, List.flatMap_cons]
    refine congrArg (· ++ _) ?_
    by_cases h1 : b.1.2 = 0 <;> by_cases h2 : b.2.2 = 0 <;> simp [h1, h2, Nat.pos_iff_ne_zero]

omit [Host] in
theorem flatMap_range {α β : Type} [Inhabited α] (F : α → List β) : ∀ l : List α, (List.range l.length).flatMap (fun j ↦ F (l.getD j default)) = l.flatMap F
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, ← flatMap_range F l]
    rfl

/-- **The row at the return.** -/
theorem end_row (he : Entry c) (H : HomeC c) (h : AtEnd c st) : TableBack c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 st := by
  obtain ⟨σ', d, res, cb, sp, bytes, pv, h6, hne, hal, hnd, hrun, E⟩ := h
  obtain ⟨hr, hcl⟩ := end_run he hrun
  obtain ⟨o1, o2, o3⟩ := E.out
  have hres : (res, 6 * claimsBytes) ∈ Done.outBlocks res cb pv := .head _
  obtain ⟨sp1, b1, hdr, -, -⟩ := Send.sent_parts.mp hrun
  have hchi := (he.sizes le_rfl hdr).2
  have hcb : ∀ j (hj : j < cb.length), (0 < 24 * cb[j].1.2 → (cb[j].1.1, 24 * cb[j].1.2) ∈ Done.outBlocks res cb pv) ∧ (0 < 24 * cb[j].2.2 → (cb[j].2.1, 24 * cb[j].2.2) ∈ Done.outBlocks res cb pv) := fun j hj ↦ by
    have hm := fun (x : BitVec 64 × Nat) (hx : x ∈ [(cb[j].1.1, 24 * cb[j].1.2), (cb[j].2.1, 24 * cb[j].2.2)]) (h0 : 0 < x.2) ↦
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, hx⟩, decide_eq_true h0⟩)) : x ∈ Done.outBlocks res cb pv)
    exact ⟨hm _ (.head _), hm _ (.tail _ (.head _))⟩
  refine ⟨σ', _, d.chi, sp, bytes, E.back, hr, ⟨E.transcript.1, pv, E.transcript.2, fun _ h ↦ List.mem_append_right _ h⟩, ⟨res, ?_, .inr ⟨_, hres, rfl, by simp only [claimsBytes]; omega⟩, fun i hi ↦ ?_⟩, inputs_back he H E.back, ?_⟩
  · exact ⟨6, ProverAsm.Bus.X64.usizeAt_of_wordAt o1 (by decide), ProverAsm.Bus.X64.usizeAt_of_wordAt o2 (BitVec.isLt _), ProverAsm.Bus.X64.usizeAt_of_wordAt o3 (by decide), le_rfl, by decide, hne, hal⟩
  · obtain ⟨c1, c2, c3, c4⟩ := E.claims i (by omega)
    obtain ⟨m1, m2⟩ := hcb i (by omega)
    obtain ⟨v1, v2⟩ := hcl i hi
    have el : (d.chi.take (d.tables.getD i default).tau).length = min (d.tables.getD i default).tau d.chi.length := List.length_take
    have a1 := held_buf c1 m1
    have a2 := held_buf c3 m2
    rw [← el] at c1 a1
    rw [v2] at c1 c2 a1
    rw [v1] at c3 c4 a2
    exact ⟨⟨_, ⟨c1.1, c2⟩, a1⟩, ⟨_, ⟨c3.1, c4⟩, a2⟩⟩
  · let bl2 := (cb.flatMap fun b ↦ [(b.1.1, 24 * b.1.2), (b.2.1, 24 * b.2.2)]).filter fun r ↦ 0 < r.2
    have hp : (pv.block 1 ++ bl2 ++ [(res, 6 * claimsBytes)]).Perm (Done.outBlocks res cb pv) :=
      (List.perm_append_comm (l₂ := [(res, 6 * claimsBytes)])).trans (show ((res, 6 * claimsBytes) :: (pv.block 1 ++ bl2)).Perm ((res, 6 * claimsBytes) :: (bl2 ++ pv.block 1)) from .cons _ List.perm_append_comm)
    refine ⟨pv.block 1 ++ bl2 ++ [(res, 6 * claimsBytes)], ?_, hp.nodup_iff.mpr hnd, fun b hb ↦ hp.mem_iff.mp hb⟩
    obtain ⟨v1, v2, -⟩ := E.transcript.2.2.1.1
    have e1 : proofFree st.data.dmem (reg c.m0 .r8) = (pv.block 1).map (·.1) := by
      refine (vecFree_eq v1 v2).trans ?_
      show (if pv.cap.toNat = 0 then [] else [pv.ptr]) = _
      unfold VecHdr.block
      by_cases h0 : pv.cap = 0
      · rw [h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right (show ¬ pv.cap.toNat = 0 from fun h ↦ h0 (BitVec.eq_of_toNat_eq h))]; rfl
    have f2 : fieldOf st.data.dmem (reg c.m0 .rdi) 2 = 6 := o3.2
    have p2 : ptrOf st.data.dmem (reg c.m0 .rdi) 1 = res := by
      show BitVec.ofNat 64 (wordOf _ _ 8) = _
      rw [show reg c.m0 .rdi + BitVec.ofNat 64 (8 * 1) = reg c.m0 .rdi + BitVec.ofNat 64 8 from rfl, o2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e2 : claimsFree st.data.dmem (reg c.m0 .rdi) = bl2.map (·.1) ++ [res] := by
      show arrayFree claimsBytes _ _ _ ++ vecFree _ _ = _
      rw [f2, p2, vecFree_eq o1 o2, free_names, ← flatMap_range _ cb, h6]
      refine congrArg (· ++ [res]) ?_
      unfold arrayFree
      refine congrArg List.flatten (List.map_congr_left fun j hj ↦ ?_)
      have hj := List.mem_range.mp hj
      obtain ⟨⟨⟨cap, c1, c2, -⟩, c3⟩, -, ⟨⟨cap', d1, d2, -⟩, d3⟩, -⟩ := E.claims j (by omega)
      obtain rfl := usize_eq c1 c3
      obtain rfl := usize_eq d1 d3
      have w := fun {a : BitVec 64} {n : Nat} (h : UsizeAt st.data.dmem a n) ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
      have z : off (res + BitVec.ofNat 64 (claimsBytes * j)) 0 = off res (claimsBytes * j) := BitVec.add_zero _
      have t : off (res + BitVec.ofNat 64 (claimsBytes * j)) 24 = off res (claimsBytes * j + 24) := off_off res _ _
      show vecFree _ (off (res + BitVec.ofNat 64 (claimsBytes * j)) 0) ++ (vecFree _ (off (res + BitVec.ofNat 64 (claimsBytes * j)) 24) ++ []) = _
      rw [z, t, vecFree_eq (w c1) (w c2), vecFree_eq (w d1) (w d2), List.append_nil, List.getD_eq_getElem _ _ (by omega)]
    rw [List.map_append, List.map_append, e1, e2, List.append_assoc]
    rfl

end

#guard_axioms end_row

end ProverAsm.Bus.X64.Table.Prove

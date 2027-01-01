module

public import ProverAsm.Commit.X64.Rows.SinceLater
public import ProverAsm.Commit.X64.Rows.DeepArm
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`: after a dispatch

`AtSite.ended`: a dispatch that ended leaves the site's blocks live, and the record of the runtime since the entry goes on
with the output among the bytes written.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.RowsDisp (Call PubSite Ended)

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S N start n : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData}
  {L : List (BitVec 64 × Nat)} {ls : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)}
  {W : BitVec 64 → Prop} {d : DataMem} {X : PubSite} {O : BitVec 64 → Prop} {G : DataMem → Prop} {nt : Nat}

/-- **After a dispatch.** -/
theorem AtSite.ended (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hnt : nt ≤ 2 ^ 62) (hX : (X.vtl, X.tramp) ∈ rowsVtables) (hO : ∀ q, O q → ∃ b ∈ L, InRange b.1 b.2 q)
    (hret : ∀ i, 608 ≤ i → i < 616 → X.Off i) {st : MachineData} (hE : Ended X (h.call nt) O G 0 st.dmem) :
    ∃ σ2 ls2, AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ2 ls2 bs (fun q => W q ∨ O q) st.dmem ∧
      ∀ q, InRegions L q → ¬O q → st.dmem.get? q = d.get? q := by
  have hp := h.site (X := X) hnt hX
  have hs := h.since
  have hpre := h.pre
  have hrt0 : RtAt rt σ0 m0.dmem := ⟨hpre.2.2.1.2.1, hpre.2.2.1.2.2.1, hpre.2.2.1.2.2.2.2.1⟩
  obtain ⟨σ2, ls2, hD, R⟩ := hE.dispatchRt (st := st) hp (hs.taskOk hpre h.more) (h.outOk hO)
  have hn := R.new
  have hla1 := hs.disp.1.2.1
  have hline : ∀ b ∈ L, ∀ i < T, b ≠ lineBlock (ls2 i) := fun b hb i hi he => by
    have hbl := h.live b hb
    have hbm := hla1.2.2 b hbl
    have h0 : 0 < b.2 := hbm.2.2.2.2.1
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_lt h0
    have hx := hD.2.2.2.2.1 i hi (b.1 + BitVec.ofNat 64 0) (by rw [← he]; exact hin)
    rcases hx with (h' | h' | ⟨j, hj, h'⟩) | h'
    · exact hla1.1 b hbl 0 h0 h'
    · exact not_none_of_some (hbm.1 0 h0) h'
    · have hjl : lineBlock (ls j) ∈ σ.live := by
        refine (hs.disp.2.2.1.1.2.2.2.1 j hj).2.1 ?_
        have h' : InRange (lineBlock (ls j)).1 (lineBlock (ls j)).2 _ := h'
        unfold InRange lineBlock lineBytes at h'
        show 0 < (ls j).2
        omega
      exact live_not_both hla1 hbl hjl (h.noline b hb j hj) hin h'
    · exact not_inRegions_nil h'
  have hsame : SameOutside d st.dmem (fun q => DispatchMem S σ pool wp T { sc with lines := ls } { m0 with dmem := d } q ∨
      O q) := fun q hq => by
    by_cases hit : q = (h.call nt).it
    · rw [hit]
      exact hE.task.trans (hs.headOk hpre h.more h.wr).zero.symm
    by_cases hret' : InRange (rspOf m0) 8 q
    · obtain ⟨j, hj, rfl⟩ := InRange.exists hret'
      have := hE.frame (608 + j) (by omega) (by omega) (hret _ (by omega) (by omega))
      have he : (h.call nt).fr (608 + j) = rspOf m0 + BitVec.ofNat 64 j := by
        show rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (608 + j) = _
        rw [← addr_add, BitVec.sub_add_cancel]
      rw [he] at this
      exact this
    refine R.mem q fun hx => hq ?_
    have gone : RtMem σ T ls d q → DispatchMem S σ pool wp T { sc with lines := ls } { m0 with dmem := d } q := fun hx => by
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
    rcases hx with hx | hx | hx | hx | ⟨r, hr, hx⟩ | ⟨hT, hx | hx⟩
    · exact absurd hx hit
    · exact .inr hx
    · refine .inl (.inl ?_)
      have hS : S ≤ (rspOf m0).toNat := hp.geo.1
      have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hp.geo.2.1
      have hlo := rsp_sub (x := rspOf m0) hS
      have hx : InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 8) q := hx
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hret'
      show InRange (rspOf m0 - BitVec.ofNat 64 S) S q
      rw [NativeRustcX64.Sym.inRange_iff (by omega)]
      omega
    · exact .inl (gone hx)
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩)))))
      · rw [List.mem_singleton.mp hr] at hx
        exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
    · exact .inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))
    · rcases ProverX64V3Clmul.Ntt.RowsDisp.Call.Rec.lateFree_mem hp hT hx with hx | hx
      · exact .inl (.inr (.inr (.inr (.inl (.inl hx)))))
      · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, hx⟩)))))
  have hs1 := hs.step (W' := O) (m' := { m0 with dmem := st.dmem }) (freed := []) (bs' := bs) hrt0 hpre.2.2.2.1 rfl hD
    (fun q hq hm => R.kept q (fun h => hq (.inl h)) hm)
    (hsame.mono fun q hq => hq.imp id .inr) (fun q hq => absurd hq not_inRegions_nil) (fun b hb => by cases hb)
    (fun b hb hor => by
      by_cases hb1 : b ∈ σ.live
      · rcases hs.new b hb1 hor with h | h
        · exact .inl h
        · exact (hn b hb (.inr h)).elim (fun h => by cases h) .inr
      · exact (hn b hb (.inl hb1)).elim (fun h => by cases h) .inr)
  refine ⟨σ2, ls2, ⟨hpre, h.more, h.stack, h.ctx, hs1, fun q hq => hq.elim (h.wr q) fun ho => ?_, fun b hb => ?_, h.new,
    hline⟩, fun q ⟨b, hb, hq⟩ hno => hsame q ?_⟩
  · obtain ⟨b, hb, hx⟩ := hO q ho
    exact .inr (h.block hb hx).1
  · exact hD.2.1 b (h.live b hb) (fun hbl => by
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hbl
      exact h.noline b hb i (List.mem_range.mp hi) he.symm) (fun h => by cases h)
  · obtain ⟨-, h2, h3, -, h5, h6, h7, -⟩ := h.block hb hq
    have hstk : ∀ q, scratch m0 S q → scratchRet m0 S q := fun q h => by
      unfold scratch at h
      unfold scratchRet
      unfold InRange at *
      omega
    rintro ((h | h | h | (h | ⟨hT, h⟩) | (h | h | h)) | h)
    · exact h5 (hstk q h)
    · exact h3 h
    · exact not_none_of_some h2 h
    · exact h7 (.inl (.inl h))
    · refine h7 (.inr ?_)
      rcases h with h | ⟨j, -, hj, h⟩
      · exact .inr ⟨hT, h⟩
      · exact .inl ⟨j, hj, .inr h⟩
    · obtain ⟨j, hj, h⟩ := h
      exact h6 (Ood.inScratch_regions hj h)
    · exact h3 h
    · exact not_none_of_some h2 h
    · exact hno h

end

#guard_axioms AtSite.ended

end

end ProverAsm.Commit.X64.Rows

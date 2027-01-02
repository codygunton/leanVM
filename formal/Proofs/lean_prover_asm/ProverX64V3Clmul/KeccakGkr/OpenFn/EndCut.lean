module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.EndRet
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotModel
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# `open`: from its last cut to its postcondition (x86-64)

- `tCallPost_of`: the run at the return has the clauses on the runtime, the transcript and the dispatch that `OpenKPost` asks for;
- `slotsCut_return`: from `SlotsCut` at `3058` the run returns with `OpenKPost`, or an allocation was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement (at' leBytes)
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive drive_bind vecBlock claimBlocks TCallPost OpenKPost Gv LineByte)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

public section

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {d : MachineData}

omit [Kraken.Labels] in
/-- What the run hands out is what the contract lets it. -/
theorem gv_of {p : BitVec 64} (h : Prov c p) : Gv c.σ c.X c.lines c.h c.mv.taken c.m0 p := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact (takes_cases h).elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))

/-- **The clauses of a return that the transcript, the runtime and the dispatch share**, for the blocks that the run holds. -/
theorem tCallPost_of (R : ORun c lines bl sp pf pv σ d) (hr : ∀ r, calleeSaved r = true → reg d r = reg c.m0 r) (hdf : d.df = false) :
    TCallPost c.rt c.N c.σ c.X c.lines c.ps c.os c.h (fun p ↦ InRange c.out 48 p) c.mv.taken bl sp pf σ c.m0 d := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := R.frame
  have hG : ∀ p, Given c p → InRegions (c.h.proof.block 1) p ∨ LineByte c.X c.lines p ∨ InRegions c.mv.taken p := fun p h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ (takes_cases h).imp_right .inr
  have h5 : ∀ p, Given c p → InRange c.out 48 p ∨ InRange c.ps psSize p ∨ InRegions (c.h.proof.block 1) p ∨ c.X.W c.lines c.m0.dmem p ∨ InRegions c.mv.taken p := fun p h ↦ by
    rcases hG p h with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (.inr (.inr h)))))
    · exact .inr (.inr (.inr (.inr h)))
  refine ⟨⟨⟨hr, fun p hp ↦ f1 p fun h ↦ hp (h.imp_right (hG p))⟩, f2, f3, fun p hp ↦ f4 p fun h ↦ hp ?_, fun p hp ↦ (f5 p hp).imp_right fun h ↦ h.imp_right (h5 p), f6, f7⟩, hdf, fun p hp ↦ gv_of (f5 p hp |>.imp_right fun h ↦ h.imp_right id),
    fun b hb h0 h1 h2 h3 ↦ R.keep b hb h0 (fun h ↦ (List.mem_append.mp h).elim h1 h3) h2, fun b hb h p hp ↦ gv_of (R.newLive b hb h p hp), R.hole, pv, R.ps, fun p hp ↦ gv_of (R.pvFrom p hp), lines, R.disp, R.since, fun i hi p hp ↦ gv_of (R.linesFrom i hi p hp),
    fun q hq ↦ R.stackX q (.inr (hq.imp_right .inl)), fun b hb ↦ ⟨(R.blocks b hb).1, (R.blocks b hb).2.1, fun p hp ↦ ?_⟩⟩
  · rcases h with h | (h | h | h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr (.inl h))))
    · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl h))))))
    · rcases hG p h with h | h | h
      · exact .inr (.inr (.inl (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl (.inr (.inr h))))))))
      · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr h))))))
    · exact .inr (.inr (.inr h))
  · have hn := R.live_off (R.blocks b hb).1 hp
    have ho := R.blOff b hb p hp
    refine ⟨gv_of ((R.blocks b hb).2.2 p hp), fun h ↦ hn (.inl h), ?_, ho.1, ho.2.1, ho.2.2⟩
    refine Classical.byContradiction fun h ↦ hn (.inr ?_)
    cases hq : d.dmem.get? p <;> simp_all

omit [Kraken.Labels] in
/-- A word as the stages' layouts state it. -/
theorem natAt_of {R : BitVec 64 → Prop} {dm : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 64) (h : WordAt dm a 8 v) (hR : ∀ i < 8, R (a + BitVec.ofNat 64 i)) : ProverAsm.Statement.NatAt R dm a 8 v := by
  have hl : (leBytes 8 v).length = 8 := by simp [leBytes]
  refine ⟨hv, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hl] at hi
    rw [ProverX64V3Clmul.Hints.get?_of_wordAt h hi]
    simp only [leBytes, List.getElem_map, List.getElem_range]
    exact congrArg some (UInt8.toNat_inj.mp (by simp))
  · rw [hl] at hi
    have : at' a i = a + BitVec.ofNat 64 i := rfl
    rw [this]; exact hR i hi

omit [Kraken.Labels] in
/-- **A vector of elements as the stages' layouts state it.** -/
theorem vecEAt_of {R : BitVec 64 → Prop} {dm : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {xs : List E} (h0 : WordAt dm a 8 b.2) (h1 : WordAt dm (a + BitVec.ofNat 64 8) 8 b.1.toNat) (h2 : WordAt dm (a + BitVec.ofNat 64 16) 8 xs.length) (hc : xs.length ≤ b.2)
    (hb : 24 * b.2 < 2 ^ 56) (hw : NoWrap b.1 (24 * b.2)) (hne : b.1 ≠ 0) (hal : b.1.toNat % 8 = 0) (hf : EsF dm b.1 xs.length fun i ↦ xs.getD i 0) (ha : ∀ i < 24, R (a + BitVec.ofNat 64 i)) (hR : ∀ q, InRange b.1 (24 * b.2) q → R q) :
    ProverAsm.Statement.VecEAt R dm a xs := by
  have at8 : ∀ o, o + 8 ≤ 24 → ∀ i < 8, R (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by rw [Prove.add_add_ofNat]; exact ha _ (by omega)
  unfold NoWrap at hw
  refine ⟨b.2, b.1.toNat, natAt_of (by omega) h0 fun i hi ↦ ha i (by omega), natAt_of b.1.isLt h1 (at8 8 (by decide)), natAt_of (by omega) h2 (at8 16 (by decide)), hc, by omega, fun h ↦ hne (BitVec.eq_of_toNat_eq h), hal, by omega, fun i hi ↦ ?_⟩
  have e : BitVec.ofNat 64 (b.1.toNat + 24 * i) = b.1 + BitVec.ofNat 64 (24 * i) := by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  have hx := hf i hi
  dsimp only at hx
  rw [show xs.getD i 0 = xs[i] from by simp [List.getD_eq_getElem?_getD, hi]] at hx
  obtain ⟨e0, e1, e2⟩ := hx.at3
  have rg : ∀ o, o + 8 ≤ 24 → ∀ t < 8, R (b.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := fun o ho t ht ↦ by
    rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
    exact hR _ (inRange_of_lt _ (by omega))
  rw [show b.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 0 = b.1 + BitVec.ofNat 64 (24 * i) from BitVec.add_zero _] at e0
  exact ⟨natAt_of (UInt64.toNat_lt _) e0 fun t ht ↦ by have := rg 0 (by decide) t ht; rwa [show b.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 0 = b.1 + BitVec.ofNat 64 (24 * i) from BitVec.add_zero _] at this,
    natAt_of (UInt64.toNat_lt _) e1 (rg 8 (by decide)), natAt_of (UInt64.toNat_lt _) e2 (rg 16 (by decide))⟩

end

section
variable [Host] {k S Sa Sr : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {P : SlotPtrs} {x : SlotState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}

omit [Host] in
/-- A word of the code's frame, by the kit's offset. -/
theorem fw_of {m : MachineData} {o v : Nat} {y : BitVec 64} (h : FW c m o v) (hy : y.toNat = v) : WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 y.toNat := by
  rw [hy, ← of_eq]; exact h

/-- **From the last cut to the return**: `OpenKPost`, or an allocation was refused. -/
theorem slotsCut_return (hp : Placed openCode k) (L : Lib c S) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (he : OEntry c) (Q : SlotsCut c lines P x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 3058)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧ OpenKPost c.rt c.N c.σ c.X c.lines c.shape c.col c.cl c.mv c.sp c.pf c.os c.h c.m0 st'.data) st := by
  obtain ⟨hp6, hp59⟩ := Q.pointCap
  have B := Q.body
  have hbl : P.blocks c = (P.inP, 98304) :: (P.ptP, 24 * c.nv) :: vecBlock P.slices :: vecBlock P.weights :: vecBlock P.point :: c.tabs := by
    unfold SlotPtrs.blocks
    rw [ite_eq_right (by omega)]
    rfl
  have H : AtL k c lines ((P.inP, 98304) :: (P.ptP, 24 * c.nv) :: vecBlock P.slices :: vecBlock P.weights :: vecBlock P.point :: c.tabs) sp pf pv σ 3058 st :=
    ⟨⟨B.rsp.trans (by rw [of_eq]), B.df, B.saved, hbl ▸ B.run⟩, hpc⟩
  obtain ⟨n9, n56⟩ := nv_lt he H.run (ptP := P.ptP) (by simp)
  have cap : ∀ b : BitVec 64 × Nat, vecBlock b ∈ (P.inP, 98304) :: (P.ptP, 24 * c.nv) :: vecBlock P.slices :: vecBlock P.weights :: vecBlock P.point :: c.tabs → 24 * b.2 < 2 ^ 56 := fun b hb ↦ (H.run.frame.2.2.1.2.2 _ (H.run.blocks _ hb).1).2.2.2.1
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  obtain ⟨a, b, T⟩ := slotTabs (by decide) Q.drive
  have hsl : x.slices.length = 64 := by rw [T.last, Array.length_toList, T.sa]; rfl
  have hrs := openSlots_length Q.drive
  have hs64 : 64 ≤ P.slices.2 := by
    -- the slices are in the block
    exact Q.slLen
  have c1 := cap P.slices (by simp)
  have c2 := cap c.mv.cb (by simp [OCall.tabs])
  have c3 := cap c.mv.bb (by simp [OCall.tabs])
  have fw : FWs c st.data.dmem (Wen c P.inP P.ptP P.slices) := fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fw_of Q.wordsA.ps rfl
    · exact fw_of Q.wordsA.out rfl
    · exact fw_of Q.wordsA.inCap rfl
    · exact fw_of Q.wordsA.inPtr rfl
    · exact fw_of Q.wordsA.lim rfl
    · exact fw_of Q.wordsC.cwPtr rfl
    · exact fw_of Q.wordsC.cwCap (nat (by omega))
    · exact fw_of Q.wordsC.bwPtr rfl
    · exact fw_of Q.wordsC.bwCap (nat (by omega))
    · exact fw_of Q.stepPt.cap (nat (by omega))
    · exact fw_of Q.stepPt.ptr rfl
    · exact fw_of Q.stepPt.len (nat (by omega))
    · exact fw_of Q.slCap (nat (by omega))
  have hf : EsF st.data.dmem P.slices.1 64 fun t ↦ x.slices.getD t 0 := by have := esF_of Q.slices; rwa [hsl] at this
  have hg : EsF st.data.dmem P.ptP c.nv fun t ↦ x.steps.rs.getD t 0 := by have := esF_of Q.stepPt.vals; rwa [hrs.1] at this
  have hh : EsF st.data.dmem P.point.1 6 fun t ↦ x.rs.getD t 0 := by have := esF_of Q.pointAt; rwa [hrs.2] at this
  have hlist : (List.range 64).map (fun t ↦ x.slices.getD t 0) = x.slices := by
    refine List.ext_getElem (by simp [hsl]) fun t h1 h2 ↦ ?_
    simp [List.getD_eq_getElem?_getD, h2]
  obtain ⟨sp2, pf2, hd⟩ : ∃ sp2 pf2, drive (Script.sendList x.slices) sp pf = some ((), sp2, pf2) := by
    have key : ∀ (xs : List E) (sp : Sponge) (pf : List UInt8), ∃ sp' pf', drive (Script.sendList xs) sp pf = some ((), sp', pf') := fun xs ↦ by
      induction xs with
      | nil => exact fun sp pf ↦ ⟨sp, pf, rfl⟩
      | cons _ xs ih => exact fun sp pf ↦ ih _ _
    exact key _ _ _
  have hlen := slots_sent Q.drive
  have hpf := he.facts.proof
  have hnv : c.input.P + 4 = c.nv := rfl
  refine (end_run (sp2 := sp2) (pf2 := pf2) hp L hadd hSa hra hSr he H fw Q.rax Q.rcx Q.rbx Q.rbp Q.r12 Q.r13 Q.r14 hf hg hh hs64 hp6 (slots_ground Q.drive) (by omega) (by rw [hlist]; exact hd)).mono fun st' h ↦ h.imp_left fun ⟨ob, pv', σ', R⟩ ↦ ⟨R.pc, R.rsp, ?_⟩
  have hjl : (x.steps.rs ++ x.rs).length = c.nv + 6 := by rw [List.length_append, hrs.1, hrs.2, hnv]
  have hcb : claimBlocks (ob, c.nv + 6) P.slices = [(ob, 24 * (c.nv + 6)), vecBlock P.slices] := by
    unfold claimBlocks
    rw [ite_eq_right (show ¬c.nv + 6 = 0 by omega), ite_eq_right (show ¬P.slices.2 = 0 by omega)]
    rfl
  have bk1 := R.run.frame.2.2.1.2.2 _ (R.run.blocks (ob, 24 * (c.nv + 6)) (by simp)).1
  have bk2 := R.run.frame.2.2.1.2.2 _ (R.run.blocks (vecBlock P.slices) (by simp)).1
  have o1 := R.out (0, BitVec.ofNat 64 (c.nv + 6)) (by simp)
  have o2 := R.out (8, ob) (by simp)
  have o3 := R.out (16, BitVec.ofNat 64 (c.nv + 6)) (by simp)
  have o4 := R.out (24, BitVec.ofNat 64 P.slices.2) (by simp)
  have o5 := R.out (32, P.slices.1) (by simp)
  have o6 := R.out (40, 64#64) (by simp)
  dsimp only at o1 o2 o3 o4 o5 o6
  rw [nat (by omega)] at o1 o3 o4
  rw [show c.out + BitVec.ofNat 64 0 = c.out from BitVec.add_zero _] at o1
  have oat : ∀ o, at' c.out o = c.out + BitVec.ofNat 64 o := fun _ ↦ rfl
  refine ⟨x.opening, sp2, pf2, σ', (ob, c.nv + 6), P.slices, ?_, ⟨?_, ?_⟩, o1, o2, o4, o5, ?_, ?_⟩
  · refine (congrArg (fun s ↦ drive s c.sp c.pf) (open_eq_openSent (i := c.input) he.facts.steps rfl he.facts.eq he.facts.inst)).trans ?_
    unfold OpenInput.openSent
    rw [drive_bind, show qkeccakSlotBits = 6 from rfl, Q.drive]
    show drive ((Script.sendList x.slices).bind _) sp pf = _
    rw [drive_bind, hd]
    rfl
  · refine vecEAt_of (b := (ob, c.nv + 6)) o1 o2 (by show WordAt _ _ 8 (x.steps.rs ++ x.rs).length; rw [hjl]; exact o3) (Nat.le_of_eq hjl) (by show 24 * (c.nv + 6) < _; omega) bk1.2.1 bk1.2.2.1 R.align ?_ (fun i hi ↦ .inl (inRange_of_lt _ (by omega))) fun q hq ↦ .inr ⟨_, by rw [hcb]; exact List.mem_cons_self .., hq⟩
    show EsF _ ob (x.steps.rs ++ x.rs).length _
    rw [hjl]
    refine R.point.congr fun t ht ↦ ?_
    unfold joinF
    have h1 := hrs.1
    rw [hnv] at h1
    split
    · next h => simp only [SlotState.opening, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
    · next h => simp only [SlotState.opening, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega), h1]
  · refine vecEAt_of (b := P.slices) (by rw [oat]; exact o4) (by rw [oat, Prove.add_add_ofNat]; exact o5) (by rw [oat, Prove.add_add_ofNat]; show WordAt _ _ 8 x.slices.length; rw [hsl]; exact o6) (by show x.slices.length ≤ _; rw [hsl]; exact hs64) c1 bk2.2.1 bk2.2.2.1 Q.slAl (by show EsF _ _ x.slices.length _; rw [hsl]; exact R.slices)
      (fun i hi ↦ .inl (by rw [oat, Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega))) fun q hq ↦ .inr ⟨_, by rw [hcb]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _), hq⟩
  · rw [hcb]
    exact R.run.blApart
  · rw [hcb]
    exact tCallPost_of R.run R.regs R.df

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slotsCut_return
